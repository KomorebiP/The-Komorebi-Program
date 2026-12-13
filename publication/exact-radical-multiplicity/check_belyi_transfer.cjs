const assert = require('node:assert/strict');

function abs(value) {
  return value < 0n ? -value : value;
}

function max(a, b) {
  return a > b ? a : b;
}

function gcd(a, b) {
  a = abs(a);
  b = abs(b);
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function radical(value) {
  let rest = abs(value);
  assert.notEqual(rest, 0n);
  let product = 1n;
  for (let p = 2n; p * p <= rest; p += p === 2n ? 1n : 2n) {
    if (rest % p !== 0n) continue;
    product *= p;
    do {
      rest /= p;
    } while (rest % p === 0n);
  }
  return product * rest;
}

function integerSquareRoot(value) {
  if (value < 2n) return value;
  let root = 1n << BigInt(Math.ceil(value.toString(2).length / 2));
  for (;;) {
    const next = (root + value / root) / 2n;
    if (next >= root) return root;
    root = next;
  }
}

let pairsChecked = 0;
for (let a = -80n; a <= 80n; a++) {
  for (let c = 1n; c <= 70n; c++) {
    if (a === 0n || gcd(a, c) !== 1n) continue;
    const imageNumerator = a ** 3n;
    const imageDenominator = 2n * c ** 3n;
    const divisor = gcd(imageNumerator, imageDenominator);
    assert.equal(2n % divisor, 0n);
    const u = imageNumerator / divisor;
    const v = imageDenominator / divisor;
    assert.ok(2n * max(abs(u), v) >= max(abs(a), c) ** 3n);
    const markedRadical = radical(u * v * (u - v));
    assert.equal((2n * a * c * (imageNumerator - imageDenominator)) % markedRadical, 0n);
    pairsChecked++;
  }
}
assert.equal(pairsChecked, 6854);

const pointsUpToSign = [];
for (let b = 1n; b <= 3n ** 4n; b++) {
  for (let a = b * b + 1n; a <= 3n ** 8n; a++) {
    const square = a ** 3n - 2n * b ** 6n;
    if (square <= 0n || gcd(a, b) !== 1n) continue;
    const v = integerSquareRoot(square);
    if (v * v === square) pointsUpToSign.push([a, b, v].map(String));
  }
}
assert.deepEqual(pointsUpToSign, [['3', '1', '5'], ['129', '10', '383']]);
assert.ok(2n * (2n * 24n ** 8n + 1n) * 24n ** 4n < 2n ** 62n);

console.log(JSON.stringify({
  pairsChecked,
  pointsUpToSign,
  towerBase: String(10n ** 12n * 55n ** 8n + 6n)
}, null, 2));
