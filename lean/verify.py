"""Rebuild from source in new directories and audit all named theorems in the four proof modules."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

def verify():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--report',type=Path,default=Path('verification.txt'))
    opts=parser.parse_args()
    root=Path(__file__).resolve().parent
    mods=[root/'Balance'/(n+'.lean') for n in ('Branch','Operator','Capacity','Cover')]+[root/'Balance.lean']
    exe=shutil.which(opts.lean) or opts.lean
    version=subprocess.check_output([exe,'--version'],cwd=root,text=True).strip()
    if 'version 4.19.0,' not in version:raise ValueError(version)
    libs=[Path(p).resolve() for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]
    libs=[p for p in libs if p!=root and not p.is_relative_to(root/'.lake'/'build') and not (p/'Balance.olean').exists() and not (p/'Balance'/'Operator.olean').exists()]
    if not any((p/'Mathlib').is_dir() for p in libs):raise RuntimeError('Use lake env, or provide the pinned mathlib and dependency object directories via LEAN_PATH.')
    rec=[version,'Mathlib pin in lakefile.toml. Fresh build with -DwarningAsError=true.',
         'Only the named mathematical statements below are checked.','']
    expected=[]
    with tempfile.TemporaryDirectory(prefix='balanced-lifts-test-') as td:
        tmp=Path(td)
        src=tmp/'src'; out=tmp/'obj'
        for d in [src,out]:(d/'Balance').mkdir(parents=True)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(x) for x in [out,*libs]))
        def run(*args):
            pr=subprocess.run([exe,'-j','3','-DwarningAsError=true',*args],cwd=src,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
            if pr.returncode:raise RuntimeError(pr.stdout)
            return pr.stdout
        for f in mods:
            rel=f.relative_to(root)
            code=f.read_text(encoding='utf8')
            if re.search(r'\b(sorry|admit|unsafe|axiom|native_decide)\b',code):raise ValueError(rel)
            ns=re.findall(r'^namespace (\S+)',code,re.M)
            thms=re.findall(r'^(?:@\[simp\] )?(?:theorem|lemma)\s+(\S+)',code,re.M)
            if f.name!='Balance.lean':
                assert len(ns)==1 and thms
                expected.extend(ns[0]+'.'+t for t in thms)
            shutil.copyfile(f,src/rel)
            run('-o',str(out/rel.with_suffix('.olean')),str(rel))
            rec.append(rel.as_posix()+'  SHA-256 '+hashlib.sha256(f.read_bytes()).hexdigest())
            print('Rebuilt',rel.as_posix(),flush=True)
        audit=src/'Audit.lean'
        audit.write_text('import Balance\n'+''.join('#print axioms '+n+'\n' for n in expected),'utf8')
        log=run(audit.name)
        seen={}
        for n,names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
            seen[n]={x.strip() for x in names.split(',') if x.strip()}
        for n in re.findall(r"'([^']+)' does not depend on any axioms",log):seen[n]=set()
        if sorted(expected)!=sorted(seen):raise RuntimeError(log)
        rec.append('')
        for n in expected:
            if seen[n]-{'propext','Quot.sound','Classical.choice'}:raise RuntimeError(n)
            rec.append(n+'  ['+', '.join(sorted(seen[n]))+']')
    rec+=['',f'{len(mods)-1} proof modules, one aggregate import, {len(expected)} theorems.','Exit status 0.']
    opts.report.write_text('\n'.join(rec)+'\n',encoding='utf8',newline='\n')
    print(rec[-2])
if __name__=='__main__':verify()