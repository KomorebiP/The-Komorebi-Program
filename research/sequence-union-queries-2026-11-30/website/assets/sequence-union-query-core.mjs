/* Fixed-label endpoint predicates, not formula totals. Komorebi P. */
export const MODEL_SHA256='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8';
export const UNION_SCOPES=Object.freeze(['modular-any','typed-full','typed-tail']);
export const UNION_PRIMES=Object.freeze([2,3,5,7]);
export const UNION_MODULI=Object.freeze([2,3,4,5,6,7,8,9,12,16,25,27,30,72,432,900]);
export const UNION_COUNTS=Object.freeze({'modular-any':1438179518,'typed-full':1475409038,'typed-tail':1484507673});
const factors={2:[2],3:[3],4:[4],5:[5],6:[2,3],7:[7],8:[8],9:[9],12:[4,3],16:[16],25:[25],27:[27],30:[2,3,5],72:[8,9],432:[16,27],900:[4,9,25]};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const ordered=(a,n)=>Array.isArray(a)&&a.every((v,i)=>Number.isSafeInteger(v)&&v>=0&&v<n&&(i===0||v>a[i-1]));
export function prepareUnionIndex(lane,modular){
  if(lane?.source_models_sha256!==MODEL_SHA256||lane.source_identity!=='CONDITIONAL'||modular?.source_identity!=='CONDITIONAL'||!Array.isArray(lane.labels)||lane.labels.length!==41013||!ordered(modular.ids,1000000)||!same(lane.labels.map(r=>r[0]),modular.ids))throw Error('Union query indexes do not share the pinned 41,013-label cohort.');
  if(!same(Object.keys(modular.moduli).map(Number).sort((a,b)=>a-b),UNION_MODULI))throw Error('Union modulus scope changed.');
  const radicalCount=lane.counts.target_radical_groups;
  if(!Number.isSafeInteger(radicalCount)||radicalCount<1||!Array.isArray(lane.radicalTargetsBySourceGroup))throw Error('Missing rational class relations.');
  const radicalTargets=lane.radicalTargetsBySourceGroup.map(row=>{if(!ordered(row,radicalCount))throw Error('Invalid rational target-class relation.');return new Set(row);});
  for(const r of lane.labels)if(r.length!==6||!Number.isSafeInteger(r[1])||!(r[2]===null||Number.isSafeInteger(r[2])&&r[2]>=0)||!Number.isSafeInteger(r[3])||r[3]<0||!Number.isSafeInteger(r[4])||r[4]<0||r[4]>=radicalTargets.length||!Number.isSafeInteger(r[5])||r[5]<0||r[5]>=radicalCount)throw Error('Invalid rational endpoint classification.');
  const components={};
  for(const m of UNION_MODULI){if(!same(modular.moduli[String(m)].factors,factors[m]))throw Error('Modulus factorization changed.');for(const q of factors[m])if(!components[q]){
    const d=modular.prime_powers[String(q)];if(!d||!Array.isArray(d.classes)||d.classes.length!==41013||!Array.isArray(d.targets)||d.classes.some(c=>!Number.isSafeInteger(c)||c< -1||c>=d.targets.length))throw Error('Invalid prime-power endpoint classes.');
    components[q]={classes:d.classes,targets:d.targets.map(row=>{if(!ordered(row,d.targets.length))throw Error('Invalid modular class relation.');return new Set(row);})};
  }}
  return {lane,modular,radicalTargets,components,positions:new Map(modular.ids.map((id,i)=>[id,i]))};
}
function position(index,id){if(!Number.isSafeInteger(id)||!index.positions.has(id))throw Error('Choose a label in the 41,013-model cohort.');return index.positions.get(id);}
function rational(index,i,j){const s=index.lane.labels[i],t=index.lane.labels[j],causalFull=t[2]===null||(s[2]!==null&&t[2]>=s[2]),spectral=index.radicalTargets[s[4]].has(t[5]),transient=s[3]>=t[3];return {causalFull,spectral,transient,full:causalFull||(spectral&&transient),tail:causalFull||spectral,source_transient:s[3],target_transient:t[3]};}
function modular(index,i,j,m){const excluded=factors[m].filter(q=>index.components[q].classes[i]<0||index.components[q].classes[j]<0);return {modulus:m,eligible:excluded.length===0,admitted:excluded.length===0&&factors[m].every(q=>{const d=index.components[q];return d.targets[d.classes[i]].has(d.classes[j]);}),excluded_prime_powers:excluded};}
function scopeValue(scope,r,m){if(!UNION_SCOPES.includes(scope))throw Error('Choose a declared typed union scope.');return m||(scope==='typed-full'?r.full:scope==='typed-tail'?r.tail:false);}
export function classifyUnionPair(index,source,target,scope){
  const i=position(index,source),j=position(index,target),r=rational(index,i,j),moduli=UNION_MODULI.map(m=>modular(index,i,j,m)),admitting=moduli.filter(m=>m.admitted).map(m=>m.modulus),basis=admitting.filter(m=>UNION_PRIMES.includes(m));
  if((admitting.length>0)!==(basis.length>0))throw Error('The modular union disagrees with its proved prime-basis reduction.');
  return {schema:1,record_id:'SUQ-01:classification:A'+String(source).padStart(6,'0')+':A'+String(target).padStart(6,'0')+':'+scope,scope,allowed:scopeValue(scope,r,admitting.length>0),self_pair:source===target,rational:r,moduli,admitting_moduli:admitting,basis_witness_moduli:basis,source_identity:'CONDITIONAL',interpretation:'Alternative fixed aligned-local endpoint predicates. Modular admission is existential, not simultaneous and not exact integer equality. This index lookup is not an operator witness.'};
}
export function unionTargets(index,source,scope){
  const i=position(index,source);if(!UNION_SCOPES.includes(scope))throw Error('Choose a declared typed union scope.');
  const s=index.lane.labels[i],spectral=index.radicalTargets[s[4]],components=UNION_PRIMES.map(p=>{const d=index.components[p],source=d.classes[i];return {classes:d.classes,targets:source<0?new Set():d.targets[source]};});
  return index.modular.ids.filter((id,j)=>{if(j===i)return false;const t=index.lane.labels[j];if(scope!=='modular-any'&&(t[2]===null||(s[2]!==null&&t[2]>=s[2])||spectral.has(t[5])&&(scope==='typed-tail'||s[3]>=t[3])))return true;return components.some(c=>c.classes[j]>=0&&c.targets.has(c.classes[j]));});
}
