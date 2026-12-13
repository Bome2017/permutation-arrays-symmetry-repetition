"""Replay the 23 recorded queries on the original pinned structural proof."""
from pathlib import Path
import tempfile, os, sys, subprocess as sp, json, re
p=Path(__file__).resolve().parent
root=p/'payload'
pkgs=Path(sys.argv[1]).resolve()
libraries=[]
for entry in json.loads((root/'lake-manifest.json').read_text())['packages']:
    src=pkgs/entry['name']
    git=['git','--no-optional-locks','-C',str(src)]
    if sp.check_output(git+['rev-parse','HEAD'],text=True).strip()!=entry['rev']:raise SystemExit('wrong revision '+str(src))
    sp.run(git+['diff','--quiet','HEAD','--'],check=True)
    libraries.append(str(src/'.lake/build/lib/lean'))
receipt=(p/'axioms.txt').read_text()
names=re.findall(r"^'(.+)' depends on axioms:",receipt,re.M)
if len(set(names))!=23:raise SystemExit('incomplete reference')
with tempfile.TemporaryDirectory() as t:
    d=Path(t)
    (d/'RequestProject').mkdir()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([t]+libraries))
    seen=set()
    def build(name):
        if name in seen:return
        f=Path('RequestProject')/(name+'.lean')
        for sub in re.findall(r'^import RequestProject\.(\w+)',(root/f).read_text(),re.M):build(sub)
        sp.run(['lean','+leanprover/lean4:v4.28.0','-o',str((d/f).with_suffix('.olean')),str(f)],cwd=root,env=env,check=True)
        seen.add(name)
    for f in sorted((root/'RequestProject').glob('*.lean')):build(f.stem)
    q=d/'Checks.lean'
    q.write_text(''.join('import RequestProject.'+z+'\n' for z in sorted(seen))+''.join('#print axioms '+n+'\n' for n in names))
    out=sp.check_output(['lean','+leanprover/lean4:v4.28.0','Checks.lean'],cwd=d,env=env,text=True)
    if out.strip()!=receipt.strip():raise SystemExit(out)
    print('23 pinned Lean axiom queries PASS')
