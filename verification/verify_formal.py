#!/usr/bin/env python3
"""Rebuild the standalone project and record the exact axiom reports."""
import argparse, hashlib, json, os, re, shutil, subprocess, time
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--lake',default='lake')
p.add_argument('--output',default='verification/lean-replay')
p.add_argument('--timeout',type=int,default=7200)
args=p.parse_args()
root=Path(__file__).resolve().parents[1]; project=root/'lean'
out=root/args.output;out.mkdir(parents=True,exist_ok=False)
lake=shutil.which(args.lake)
if lake is None:raise SystemExit('Install the pinned Lean toolchain first.')
env=dict(os.environ,LEAN_NUM_THREADS='1')
env['PATH']=str(Path(lake).parent)+os.pathsep+env.get('PATH','')
sources=sorted(x for x in project.rglob('*.lean') if '.lake' not in x.parts)
meta={'status':'RUNNING','source_sha256':{str(x.relative_to(root)):hashlib.sha256(x.read_bytes()).hexdigest() for x in sources+[project/'lean-toolchain',project/'lakefile.toml',project/'lake-manifest.json']},'commands':[]}
try:
    for label,cmd in [('lean-version',['lean','--version']),('lake-version',[lake,'--version']),('clean',[lake,'clean','campaign_ii']),('build',[lake,'build']),('axioms',[lake,'env','lean','-j','1','Audit.lean'])]:
        start=time.monotonic()
        r=subprocess.run(cmd,cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=args.timeout)
        (out/(label+'.log')).write_text(r.stdout)
        meta['commands'].append({'label':label,'argv':cmd,'exit_code':r.returncode,'elapsed_seconds':time.monotonic()-start})
        if r.returncode:raise RuntimeError(label+' failed; see log')
        if label=='axioms':
            names=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",r.stdout,re.M)
            expected=re.findall(r'^#print axioms (\S+)',(project/'Audit.lean').read_text(),re.M)
            actual={n:set(x.strip() for x in a.split(',') if x.strip()) for n,a in names}
            assert set(expected)<=set(actual),(expected,actual)
            assert all(actual[n]<={'propext','Classical.choice','Quot.sound'} for n in expected),actual
            meta['axioms']={n:sorted(actual[n]) for n in expected}
    meta['status']='PASS'
except BaseException:
    meta['status']='FAIL'
    raise
finally:
    (out/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n')
print('PASS: fresh build and standard-axiom audit')
