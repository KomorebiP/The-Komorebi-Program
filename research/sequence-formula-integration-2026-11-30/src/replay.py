from pathlib import Path
import os,subprocess,sys
root=Path(__file__).resolve().parents[1]
env=dict(os.environ,PYTHONPATH=str(root/'tools'))
subprocess.run([sys.executable,'-B','-m','unittest','discover','-s','tests','-p','test_sequence_formula_ingestion.py','-v'],cwd=root,env=env,check=True)
subprocess.run(['node','--test','tests/test_sequence_formula_integration.mjs'],cwd=root,check=True)
