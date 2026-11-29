// Exact rational quadratic Hankel classifier. Theorem O; coefficients ascending.
const abs=x=>x<0n?-x:x;
function igcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function rat(n,d=1n){if(!d)throw Error('A denominator cannot be zero.');if(d<0n){n=-n;d=-d;}const g=igcd(n,d);return[n/g,d/g];}
function parse(value){
 const s=String(value).trim();if(s.replace(/[^0-9]/g,'').length>32)throw Error('Use at most 32 digits per coefficient.');
 if(/^[+-]?\d+\/[+-]?\d+$/.test(s)){const[n,d]=s.split('/');return rat(BigInt(n),BigInt(d));}
 if(/^[+-]?(?:\d+(?:\.\d*)?|\.\d+)$/.test(s)){
  const sign=s.startsWith('-')?-1n:1n,parts=s.replace(/^[+-]/,'').split('.'),places=(parts[1]||'').length;
  return rat(sign*BigInt((parts[0]||'0')+(parts[1]||'')),10n**BigInt(places));
 }
 throw Error('Enter integers, fractions, or finite decimals.');
}
const rtext=([n,d])=>d===1n?String(n):n+'/'+d;
const trim=p=>{p=[...p];while(p.length&&!p.at(-1))p.pop();return p;};
function mul(a,b){if(!a.length||!b.length)return[];const c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return trim(c);}
function power(p,n){let r=[1n];for(let i=0;i<n;i++)r=mul(r,p);return r;}
function primitive(p){p=trim(p);if(!p.length)return[];let g=0n;for(const x of p){g=igcd(g,x);if(g===1n)break;}if(p.at(-1)<0n)g=-g;return p.map(x=>x/g);}
function remainder(p,q){p=primitive(p);q=primitive(q);if(!q.length)throw Error('Zero polynomial divisor.');while(p.length>=q.length&&p.length){const k=p.length-q.length,t=p.at(-1),v=q.at(-1);p=p.map(x=>v*x);q.forEach((x,j)=>p[k+j]-=t*x);p=primitive(p);}return p;}
function pgcd(p,q){p=primitive(p);q=primitive(q);while(q.length)[p,q]=[q,remainder(p,q)];return p[0]<0n?p.map(x=>-x):p;}
function divide(p,q){p=trim(p);q=trim(q);if(!q.length)throw Error('Zero polynomial divisor.');const out=Array(Math.max(0,p.length-q.length+1)).fill(0n);while(p.length>=q.length&&p.length){const k=p.length-q.length;if(p.at(-1)%q.at(-1))throw Error('Polynomial exact division failed.');const v=p.at(-1)/q.at(-1);out[k]=v;q.forEach((x,j)=>p[k+j]-=v*x);p=trim(p);}if(p.length)throw Error('Nonzero polynomial remainder.');return trim(out);}
function det(matrix){if(!matrix.length)return 1n;const a=matrix.map(x=>[...x]);let sign=1n,last=1n;for(let k=0;k<a.length-1;k++){if(!a[k][k]){const j=a.findIndex((r,i)=>i>k&&r[k]);if(j<0)return 0n;[a[k],a[j]]=[a[j],a[k]];sign=-sign;}const v=a[k][k];for(let i=k+1;i<a.length;i++){for(let j=k+1;j<a.length;j++){const x=v*a[i][j]-a[i][k]*a[k][j];if(x%last)throw Error('Determinant exact division failed.');a[i][j]=x/last;}a[i][k]=0n;}last=v;}return sign*a.at(-1).at(-1);}
function terms(a,b,c,count){const moments=[];let binomial=1n;for(let m=0;m<count;m++){const n=BigInt(m);moments.push((a+b*n+c*n*(n-1n))*binomial);binomial=binomial*2n*(2n*n+1n)/(n+1n);}const cache=new Map();function block(n,k){const key=n+','+k;if(!cache.has(key))cache.set(key,det(Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>moments[i+j+k]))));return cache.get(key);}return Array.from({length:count},(_,n)=>block(Math.floor((n+1)/2),0)*block(Math.floor(n/2),1));}
export function classify(a,b,c){
 const values=[a,b,c].map(parse),scale=values.reduce((l,[,d])=>l/igcd(l,d)*d,1n),[aa,bb,cc]=values.map(([n,d])=>n*(scale/d));
 const A=4n*aa*aa,p=-8n*aa+8n*bb-24n*cc,q=24n*aa*aa-32n*aa*bb-96n*aa*cc+16n*bb*bb;
 const g=[A*A,A*p,q,p,1n],k=[16n*aa**4n,16n*aa*aa*(bb-2n*aa),24n*aa*aa-16n*aa*bb+48n*aa*cc,4n*(bb-2n*aa),1n];
 const gamma=mul(mul([-2n*aa,1n],g),k),J=trim([...gamma].reverse()),D=power(J,7),prefix=terms(aa,bb,cc,64);
 const H=trim(Array.from({length:64},(_,n)=>{let s=0n;for(let i=0;i<=Math.min(n,D.length-1);i++)s+=D[i]*prefix[n-i];return s;}));
 let common=[1n],U=H;for(let i=0;i<7;i++){const part=pgcd(U,J);if(part.length===1&&part[0]===1n)break;if(part[0]!==1n)throw Error('Gcd normalization failed.');common=mul(common,part);U=divide(U,part);}
 const V=divide(D,common),degree=V.length-1,rec=[...V].reverse().map((x,i)=>rtext(rat(x,scale**BigInt(degree-i))));
 return{parameters:values.map(rtext),integer_scale:String(scale),integer_parameters:[aa,bb,cc].map(String),order:degree,
  recurrence_ascending:rec,recurrence_starts_at:Math.max(1,U.length-degree),gf_variable:'Generating function of scale**N * W[N]',
  numerator:U.map(String),denominator:V.map(String),uncancelled_numerator:H.map(String),uncancelled_denominator:D.map(String),common_factor:common.map(String),
  prefix_terms_used:64,first_terms:prefix.slice(0,8).map((x,i)=>rtext(rat(x,scale**BigInt(i)))),basis:'Theorem K plus formal generating-function reduction; not recurrence fitting'};
}
