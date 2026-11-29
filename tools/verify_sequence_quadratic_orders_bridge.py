"""Compare the independent Python and BigInt quadratic-order implementations."""
import argparse,itertools,json,shutil,subprocess
from pathlib import Path
from sequence_quadratic_orders import classify,terms
from fractions import Fraction as F

def main(output,node):
    cases=[(0,b,c) for b,c in itertools.product(range(-3,4),repeat=2)]
    cases += [(a,b,c) for a in [-1,1,2] for b,c in itertools.product([-1,0,1,2],repeat=2)]
    cases += [('0','3/2','1'),('0','-1/3','0'),('0','0','-2/7'),('1/2','1/3','1/5')]
    cases=[list(map(str,row)) for row in cases]
    script=Path(__file__).with_name('test_sequence_quadratic_orders_bridge.mjs')
    process=subprocess.run([node,str(script)],input=json.dumps(cases),text=True,capture_output=True,check=True,timeout=120)
    rows=json.loads(process.stdout);assert len(rows)==len(cases)==101
    for values,got in zip(cases,rows):
        expected=classify(*values)
        for key in ['parameters','integer_scale','integer_parameters','order','recurrence_ascending','recurrence_starts_at',
                    'numerator','denominator','uncancelled_numerator','uncancelled_denominator','common_factor']:
            value=expected[key]
            if key in ['integer_scale']:value=str(value)
            elif key not in ['parameters','order','recurrence_ascending','recurrence_starts_at']:value=list(map(str,value))
            assert got[key]==value,(values,key)
        prefix=terms(*expected['integer_parameters'],8);scale=expected['integer_scale']
        assert got['first_terms']==[str(F(x,scale**n)) for n,x in enumerate(prefix)]
    report={'status':'passed','rational_or_integer_cases':101,'invalid_inputs_rejected':3,
      'matched':'orders, full recurrence vectors, every reduced/unreduced GF coefficient, cancellation factors, rational scaling, first eight defining terms',
      'scope':'Finite cross-language implementation check, not a universal proof.'}
    output.parent.mkdir(parents=True,exist_ok=True);output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(report))

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);parser.add_argument('--node',default=shutil.which('node') or 'node');args=parser.parse_args();main(args.output,args.node)
