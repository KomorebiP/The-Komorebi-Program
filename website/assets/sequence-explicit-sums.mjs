/* Exact finite sums for regular rational models over Q. Komorebi P. */
import {modelReading} from './sequence-record-reading.mjs';
export function finiteSumReading(model){
  const view=modelReading(model),d=view.denominator_degree;
  const note='Let P(x)=sum p_t x^t and Q(x)=sum q_j x^j, with q_0 nonzero. Here b(n)=a('+model.offset+'+n), n>=0. The sum is finite. Empty products and 0^0 equal 1. This is an exact identity of the fixed rational model over Q; its OEIS identification remains CONDITIONAL.';
  if(d===0)return {id:'SLN-01:finite-sum',title:'Direct coefficient formula',kind:'Finite sums',expression:'b(n) = p_n / q_0, n >= 0; p_n = 0 beyond P',latex:'b(n)=p_n/q_0,\\qquad n\\geq0',note};
  const fibonacci=model.p.join(',')==='0,1'&&model.q.join(',')==='1,-1,-1';
  if(fibonacci)return {id:'SLN-01:finite-sum',title:'Finite binomial sum',kind:'Finite sums',expression:'b(0)=0; b(n)=sum(j=0..floor((n-1)/2)) binomial(n-1-j,j), n>=1',latex:'\\begin{aligned}b(0)&=0,\\\\b(n)&=\\sum_{j=0}^{\\lfloor(n-1)/2\\rfloor}\\binom{n-1-j}{j},\\\\&\\qquad n\\geq1.\\end{aligned}',note};
  return {id:'SLN-01:finite-sum',title:'Finite multinomial sum',kind:'Finite sums',expression:'b(n) = sum(t + m_1 + 2m_2 + ... + '+d+'m_'+d+' = n) (p_t/q_0) * multinomial(m_1+...+m_'+d+'; m_1,...,m_'+d+') * product(j=1..'+d+') (-q_j/q_0)^m_j; all indices >= 0',latex:'b(n)=\\sum_{\\substack{t+\\sum_{j=1}^{'+d+'}j m_j=n\\\\t,m_1,\\ldots,m_{'+d+'}\\geq0}}\\frac{p_t}{q_0}\\binom{\\sum_{j=1}^{'+d+'}m_j}{m_1,\\ldots,m_{'+d+'}}\\prod_{j=1}^{'+d+'}\\left(-\\frac{q_j}{q_0}\\right)^{m_j}',note};
}

export function formulaKind(title='',kind=''){
  const declared={'finite sum':'Finite sums','coefficient formula':'Coefficient formulas','generating function':'Generating functions','recurrence':'Recurrences','differential equation':'Differential equations','closed form':'Closed forms'};
  if(Object.hasOwn(declared,String(kind).trim().toLowerCase()))return declared[String(kind).trim().toLowerCase()];
  const text=(title+' '+kind).toLowerCase();
  if(/differential equation/.test(text))return 'Differential equations';
  if(/recurr/.test(text))return 'Recurrences';
  if(/generating|\bogf\b|\begf\b/.test(text))return 'Generating functions';
  if(/sum|binomial|multinomial/.test(text))return 'Finite sums';
  if(/binet|closed|explicit/.test(text))return 'Closed forms';
  if(/coefficient/.test(text))return 'Coefficient formulas';
  return 'Other formulas and definitions';
}

export function formulaGroupOrder(kinds){
  const present=new Set(kinds),priority=['Closed forms','Other formulas and definitions','Finite sums','Recurrences','Differential equations','Generating functions','Coefficient formulas'];
  return [...priority.filter(k=>present.has(k)),...present].filter((k,i,all)=>all.indexOf(k)===i);
}
