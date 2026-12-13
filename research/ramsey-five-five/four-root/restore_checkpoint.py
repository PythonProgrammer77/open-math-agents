"""Reassemble and verify the selected public release archives."""
from pathlib import Path
from urllib.request import Request,urlopen
from hashlib import sha256
from tempfile import NamedTemporaryFile
import argparse,json,shutil,os

def restore(out,path,record):
    target=out/path;target.parent.mkdir(parents=True,exist_ok=True)
    if target.exists():
        assert sha256(target.read_bytes()).hexdigest()==record['sha256'],target
        return
    with NamedTemporaryFile(dir=target.parent,delete=False) as f:
        tmp=Path(f.name)
        try:
            whole=sha256();size=0
            for part in record['parts']:
                with urlopen(Request(part['url'],headers={'User-Agent':'Ramsey-certificate-replay'}),timeout=90) as remote:
                    data=remote.read()
                assert len(data)==part['size'] and sha256(data).hexdigest()==part['sha256'],part['name']
                whole.update(data);size+=len(data);f.write(data)
            assert size==record['size'] and whole.hexdigest()==record['sha256'],path
            f.close();os.replace(tmp,target)
        finally:
            tmp.unlink(missing_ok=True)
    print(path,record['sha256'])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('directory',type=Path);p.add_argument('archives',nargs='*',help='archive paths from certificate-index.json; default is all')
    a=p.parse_args();records=json.loads(Path(__file__).with_name('certificate-index.json').read_text())['files']
    for f in a.archives or records:restore(a.directory,f,records[f])
