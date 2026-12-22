import tempfile, unittest
from pathlib import Path
from discovery import neural_index as ni
try:
    import numpy as np
except ImportError:
    np=None

@unittest.skipIf(np is None,"requires numpy")
class NeuralIndexTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.out=Path(self.temp.name)
        self.manifest={"lock":{"model":"fixture"},"dimension":2,"shards":3,"count":4}
        ni.atomic_json(self.out/"manifest.json",self.manifest)
    def tearDown(self):self.temp.cleanup()
    def shard(self,i,names,values):
        meta,vec=ni.shard_files(self.out,i);np.save(vec,np.array(values,dtype=np.float32).reshape(-1,2))
        ni.atomic_json(meta,{"lock":self.manifest["lock"],"names":names,"missing":[],"sha256":ni.hash_file(vec)})
    def test_exact_across_shards(self):
        self.shard(0,["d","a"],[[1,0],[1,0]])
        self.shard(1,["b"],[[0.5,0.5]])
        self.shard(2,["c"],[[0,1]])
        result=ni.search_vectors(self.out,np.array([[1,0],[0,1]],dtype=np.float32),3)
        self.assertTrue(result["complete"])
        self.assertEqual([r["name"] for r in result["hits"][0]],["a","d","b"])
        self.assertEqual([r["name"] for r in result["hits"][1]],["c","b","a"])
    def test_partial_requires_opt_in(self):
        self.shard(0,["d"],[[1,0]])
        query=np.array([[1,0]],dtype=np.float32)
        with self.assertRaises(ValueError):ni.search_vectors(self.out,query,1)
        r=ni.search_vectors(self.out,query,1,False)
        self.assertFalse(r["complete"]);self.assertEqual(r["indexed"],1)
    def test_corruption_rejected(self):
        self.shard(0,["d"],[[1,0]])
        _,p=ni.shard_files(self.out,0)
        p.write_bytes(b"bad")
        with self.assertRaises(ValueError):ni.search_vectors(self.out,np.array([[1,0]],dtype=np.float32),1,False)
if __name__=="__main__":unittest.main()
