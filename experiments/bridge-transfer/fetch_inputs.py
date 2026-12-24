"""Fetch pinned benchmark inventories; never execute upstream proof bodies."""
import json, pathlib, hashlib, urllib.request
P=pathlib.Path('.')
REV='c680a76783d26778c910823416cc40a48df7518d'
f=json.load(open('frozen.json'))
assets={'equations.txt':('data/equations.txt','e30e1a6735011ff36fdb228d37b232eb7cda9d4a836cbbefc69c07e6871c8010'),'subgraph.lean':('equational_theories/Subgraph.lean','63fd9ade107c888ca9b04d57f0a1ee8f0b0fb324fb4646cdac7404f8741301cd')}
for p,h in f['source_hashes'].items(): assets[p]=('equational_theories/Generated/VampireProven/'+pathlib.Path(p).name,h)
for name,(path,digest) in assets.items():
 p=P/name;p.parent.mkdir(exist_ok=True,parents=True)
 data=p.read_bytes() if p.exists() else urllib.request.urlopen(f'https://raw.githubusercontent.com/teorth/equational_theories/{REV}/{path}',timeout=60).read()
 assert hashlib.sha256(data).hexdigest()==digest,name
 p.write_bytes(data)
 print(name,digest)
