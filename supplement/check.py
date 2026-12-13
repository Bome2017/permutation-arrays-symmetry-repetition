"""Replay existing proof objects only. No SAT solver or design search is run."""
import argparse, csv, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
if not __debug__: raise SystemExit("Run with Python assertions enabled")
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'psca'))
import psca_indep
P=argparse.ArgumentParser()
P.add_argument('--volumes',type=Path,help='Folder of split zstd traces')
P.add_argument('--all-drat',action='store_true',help='Very slow. Check the four URS DRAT traces too')
P.add_argument('--checker',default='drat-trim')
args=P.parse_args()
if args.all_drat and not args.volumes: P.error('--all-drat requires --volumes')
def digest(f):
    h=hashlib.sha256()
    with f.open('rb') as s:
        for chunk in iter(lambda:s.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()
def check(cnf,proof):
    out=subprocess.run([args.checker,str(cnf),str(proof)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
    assert b's VERIFIED' in out.stdout, out.stdout[-500:]
    print(cnf.name,'DRAT VERIFIED',flush=True)
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    for m in (2,3):
        f,_,report=psca_indep.build(9,3,identity_multiplicity=m)
        meta=json.loads((here/'psca'/f'BRANCH{m}.json').read_text())
        assert report['repeats_allowed'] and not report['global_distinctness'] and not report['strict_rows']
        assert f.n==meta['cnf_variables'] and len(f.cl)==meta['cnf_clauses']
        path=d/(meta['branch']+'.cnf')
        path.write_bytes(f.dimacs().encode())
        proof=here/'psca'/(meta['branch']+'.drat')
        assert digest(path)==meta['cnf_sha256'] and digest(proof)==meta['proof_sha256']
        check(path,proof)
    subprocess.run([sys.executable,'-I','-B',str(here/'urs/scripts/regenerate_cnfs.py'),'--output',str(d/'urs')],check=True)
    meta=list(csv.DictReader((here/'urs/PAYLOAD_CONTENTS.tsv').read_text().splitlines(),delimiter='\t'))
    assert len([r for r in meta if r['kind']=='DRAT'])==4
    for r in meta:
        f=Path(r['path'])
        if r['kind']=='CNF':
            assert digest(d/'urs'/f.name)==r['sha256']
        if r['kind']!='DRAT' or not args.volumes:continue
        chunks=sorted(args.volumes.glob(f.name+'.zst.??'))
        assert chunks, f.name
        hasher=hashlib.sha256()
        dest=d/f.name
        with subprocess.Popen(['zstd','-dcq'],stdin=subprocess.PIPE,stdout=dest.open('wb')) as z:
            for c in chunks:
                with c.open('rb') as a:shutil.copyfileobj(a,z.stdin)
            z.stdin.close()
            assert z.wait()==0
        assert dest.stat().st_size==int(r['bytes']) and digest(dest)==r['sha256']
        print(f.name,'proof bytes PASS',flush=True)
        if args.all_drat:check(d/'urs'/(f.stem+'.cnf'),dest)
        dest.unlink()
    if not args.volumes:print('URS proof volume omitted. Use --volumes for trace hashes.')
    if not args.all_drat:print('URS DRAT acceptance rests on archived checker receipts.')
print("PASS")
