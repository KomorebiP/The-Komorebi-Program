import pathlib,subprocess,sys
D=pathlib.Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,'-B','-m','unittest','discover','-s','tests','-v'],cwd=D,check=True)
subprocess.run([sys.executable,'-B',str(D/'src/scan_quadratic.py'),*sys.argv[1:]],check=True)
