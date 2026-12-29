/* Leitor de QR para a página do Dochi Café. Só é usado quando o navegador não
   tem um leitor próprio, como o Safari do iPhone. Lê as versões 1 a 10 do QR,
   que cobrem os endereços das mesas. Nenhuma imagem sai do aparelho. */
(function (global) {
  'use strict';

  // Para cada nível e versão: correção por bloco e grupos de [blocos, dados].
  const BLOCOS = {"L":[[7,[1,19]],[10,[1,34]],[15,[1,55]],[20,[1,80]],[26,[1,108]],[18,[2,68]],[20,[2,78]],[24,[2,97]],[30,[2,116]],[18,[2,68],[2,69]]],"M":[[10,[1,16]],[16,[1,28]],[26,[1,44]],[18,[2,32]],[24,[2,43]],[16,[4,27]],[18,[4,31]],[22,[2,38],[2,39]],[22,[3,36],[2,37]],[26,[4,43],[1,44]]],"Q":[[13,[1,13]],[22,[1,22]],[18,[2,17]],[26,[2,24]],[18,[2,15],[2,16]],[24,[4,19]],[18,[2,14],[4,15]],[22,[4,18],[2,19]],[20,[4,16],[4,17]],[24,[6,19],[2,20]]],"H":[[17,[1,9]],[28,[1,16]],[22,[2,13]],[16,[4,9]],[22,[2,11],[2,12]],[28,[4,15]],[26,[4,13],[1,14]],[26,[4,14],[2,15]],[24,[4,12],[4,13]],[28,[6,15],[2,16]]]};
  const ALINHAMENTO = [[],[6,18],[6,22],[6,26],[6,30],[6,34],[6,22,38],[6,24,42],[6,26,46],[6,28,50]];
  const NIVEIS = ['M', 'L', 'H', 'Q'];

  /* ---------- Correção de erros (Reed-Solomon) ---------- */
  const EXP = new Uint8Array(512), LOG = new Uint8Array(256);
  for (let i = 0, x = 1; i < 255; i++) {
    EXP[i] = EXP[i + 255] = x;
    LOG[x] = i;
    x <<= 1;
    if (x & 256) x ^= 0x11d;
  }
  const vezes = (a, b) => (a && b ? EXP[LOG[a] + LOG[b]] : 0);
  const inverso = a => EXP[255 - LOG[a]];
  const valor = (p, x) => p.reduceRight((s, c) => vezes(s, x) ^ (c || 0), 0);

  function sindromes(bloco, n) {
    const s = [];
    for (let i = 0; i < n; i++) s.push(bloco.reduce((a, b) => vezes(a, EXP[i]) ^ b, 0));
    return s;
  }
  function corrigir(bloco, n) {
    const s = sindromes(bloco, n);
    if (s.every(x => !x)) return bloco;
    let c = [1], b = [1], L = 0, m = 1, db = 1;
    for (let k = 0; k < n; k++) {
      let d = s[k];
      for (let i = 1; i <= L; i++) d ^= vezes(c[i] || 0, s[k - i]);
      if (!d) { m++; continue; }
      const antes = c.slice(), f = vezes(d, inverso(db));
      b.forEach((x, i) => { c[i + m] = (c[i + m] || 0) ^ vezes(f, x); });
      if (2 * L <= k) { L = k + 1 - L; b = antes; db = d; m = 1; } else m++;
    }
    if (2 * L > n) return null;
    const omega = [];
    for (let i = 0; i < n; i++) {
      omega[i] = 0;
      for (let j = 0; j <= i; j++) omega[i] ^= vezes(c[j] || 0, s[i - j]);
    }
    const derivada = c.map((_, i) => (i % 2 ? 0 : c[i + 1] || 0));
    const certo = bloco.slice();
    let achados = 0;
    for (let i = 0; i < bloco.length; i++) {
      const x = EXP[bloco.length - 1 - i], xi = inverso(x);
      if (valor(Array.from(c, v => v || 0), xi)) continue;
      const base = valor(derivada, xi);
      if (!base) return null;
      certo[i] ^= vezes(x, vezes(valor(omega, xi), inverso(base)));
      achados++;
    }
    return achados === L && sindromes(certo, n).every(x => !x) ? certo : null;
  }

  /* ---------- Imagem em preto e branco, com limiar local ---------- */
  function binarizar(img) {
    const { width: w, height: h, data } = img;
    const cinza = new Uint8Array(w * h), soma = new Uint32Array((w + 1) * (h + 1));
    for (let y = 0, i = 0; y < h; y++) {
      let linha = 0;
      for (let x = 0; x < w; x++, i++) {
        const k = i * 4;
        cinza[i] = (data[k] * 77 + data[k + 1] * 150 + data[k + 2] * 29) >> 8;
        linha += cinza[i];
        soma[(y + 1) * (w + 1) + x + 1] = soma[y * (w + 1) + x + 1] + linha;
      }
    }
    const r = Math.max(8, Math.round(Math.min(w, h) / 10)), bits = new Uint8Array(w * h);
    for (let y = 0; y < h; y++) {
      const a = Math.max(0, y - r), b = Math.min(h, y + r + 1);
      for (let x = 0; x < w; x++) {
        const e = Math.max(0, x - r), d = Math.min(w, x + r + 1);
        const media = (soma[b * (w + 1) + d] - soma[a * (w + 1) + d] - soma[b * (w + 1) + e] + soma[a * (w + 1) + e]) / ((b - a) * (d - e));
        bits[y * w + x] = cinza[y * w + x] < media * 0.93 - 2 ? 1 : 0;
      }
    }
    return { w, h, em: (x, y) => { x = Math.floor(x); y = Math.floor(y); return x >= 0 && y >= 0 && x < w && y < h ? bits[y * w + x] : 0; } };
  }

  /* ---------- Os três marcadores dos cantos ---------- */
  function proporcao(f) {
    const total = f[0] + f[1] + f[2] + f[3] + f[4];
    if (total < 7) return 0;
    const m = total / 7, t = m * 0.6;
    return Math.abs(f[0] - m) < t && Math.abs(f[1] - m) < t && Math.abs(f[2] - 3 * m) < 2.1 * t &&
      Math.abs(f[3] - m) < t && Math.abs(f[4] - m) < t ? total : 0;
  }
  // Conta as cinco faixas que cruzam o ponto em uma direção e devolve o centro.
  function cruzar(b, x, y, dx, dy, maximo) {
    const f = [0, 0, 0, 0, 0];
    let i = 0;
    while (b.em(x - dx * i, y - dy * i) && f[2] <= maximo) { f[2]++; i++; }
    const cor = [0, 1];
    for (let k = 1; k >= 0; k--) while (b.em(x - dx * i, y - dy * i) === cor[1 - k] && f[k] <= maximo) { f[k]++; i++; }
    let j = 1;
    while (b.em(x + dx * j, y + dy * j) && f[2] <= maximo) { f[2]++; j++; }
    const metade = j;
    for (let k = 3; k <= 4; k++) while (b.em(x + dx * j, y + dy * j) === cor[k - 3] && f[k] <= maximo) { f[k]++; j++; }
    const total = proporcao(f);
    if (!total) return null;
    const fim = metade - 0.5, inicio = fim - f[2];
    return { total, desvio: (fim + inicio) / 2 };
  }
  function marcadores(b) {
    const grupos = [];
    for (let y = 1; y < b.h; y += 2) {
      let f = [0, 0, 0, 0, 0], cor = 0, n = 0;
      for (let x = 0; x <= b.w; x++) {
        const atual = x < b.w ? b.em(x, y) : 1 - cor;
        if (atual === cor) { n++; continue; }
        f = [f[1], f[2], f[3], f[4], n];
        // Terminou uma faixa preta: pode ser a quinta do marcador.
        if (cor && proporcao(f)) {
          let cx = x - f[4] - f[3] - f[2] / 2, cy = y + 0.5;
          const limite = f[0] + f[1] + f[2] + f[3] + f[4];
          const v = cruzar(b, cx, cy, 0, 1, limite);
          if (v) {
            cy += v.desvio;
            const h = cruzar(b, cx, cy, 1, 0, limite);
            if (h) {
              cx += h.desvio;
              const m = (v.total + h.total) / 14;
              const g = grupos.find(p => Math.hypot(p.x / p.n - cx, p.y / p.n - cy) < 2.5 * m);
              if (g) { g.x += cx; g.y += cy; g.m += m; g.n++; } else grupos.push({ x: cx, y: cy, m, n: 1 });
            }
          }
        }
        cor = atual;
        n = 1;
      }
    }
    return grupos.map(g => ({ x: g.x / g.n, y: g.y / g.n, m: g.m / g.n, n: g.n }))
      .sort((p, q) => q.n - p.n).slice(0, 9);
  }
  // Combinações de três marcadores, da mais parecida com um quadrado à menos.
  function trios(ps) {
    const r = [];
    for (let i = 0; i < ps.length; i++) for (let j = i + 1; j < ps.length; j++) for (let k = j + 1; k < ps.length; k++) {
      const t = [ps[i], ps[j], ps[k]], ms = t.map(p => p.m);
      if (Math.max(...ms) > 1.9 * Math.min(...ms)) continue;
      const d = (a, c) => Math.hypot(a.x - c.x, a.y - c.y);
      const lados = [d(t[1], t[2]), d(t[0], t[2]), d(t[0], t[1])];
      const q = lados.indexOf(Math.max(...lados));
      const canto = t[q];
      let [a, c] = t.filter(p => p !== canto);
      const da = d(canto, a), dc = d(canto, c), h = lados[q];
      const erro = Math.abs(da - dc) / Math.max(da, dc) + Math.abs(h * h - da * da - dc * dc) / (h * h);
      if (erro > 0.9 || Math.min(da, dc) < 10 * Math.min(...ms)) continue;
      if ((a.x - canto.x) * (c.y - canto.y) - (a.y - canto.y) * (c.x - canto.x) < 0) [a, c] = [c, a];
      r.push({ canto, direita: a, baixo: c, erro: erro - Math.min(...t.map(p => p.n)) * 0.002 });
    }
    return r.sort((p, q) => p.erro - q.erro).slice(0, 6);
  }

  /* ---------- Grade de módulos ---------- */
  // Do centro do marcador até a borda de fora são 3,5 módulos.
  function raio(b, de, para) {
    const d = Math.hypot(para.x - de.x, para.y - de.y), ux = (para.x - de.x) / d, uy = (para.y - de.y) / d;
    const medir = s => {
      let t = 0;
      for (const cor of [1, 0, 1]) {
        while (t < d && b.em(de.x + s * ux * t, de.y + s * uy * t) === cor) t += 0.5;
      }
      return t;
    };
    return (medir(1) + medir(-1)) / 7;
  }
  // Leva quatro pontos da grade aos quatro pontos da foto.
  function perspectiva(g, f) {
    const M = [];
    g.forEach(([x, y], i) => {
      const [u, v] = f[i];
      M.push([x, y, 1, 0, 0, 0, -u * x, -u * y, u], [0, 0, 0, x, y, 1, -v * x, -v * y, v]);
    });
    for (let c = 0; c < 8; c++) {
      let p = c;
      for (let l = c + 1; l < 8; l++) if (Math.abs(M[l][c]) > Math.abs(M[p][c])) p = l;
      if (Math.abs(M[p][c]) < 1e-9) return null;
      [M[c], M[p]] = [M[p], M[c]];
      for (let l = 0; l < 8; l++) if (l !== c) {
        const k = M[l][c] / M[c][c];
        for (let q = c; q < 9; q++) M[l][q] -= k * M[c][q];
      }
    }
    const a = M.map((l, i) => l[8] / l[i]);
    return (x, y) => {
      const z = a[6] * x + a[7] * y + 1;
      return [(a[0] * x + a[1] * y + a[2]) / z, (a[3] * x + a[4] * y + a[5]) / z];
    };
  }
  // Procura o marcador pequeno, perto do canto de baixo à direita.
  function alinhar(b, t, lado) {
    const k = (lado - 10) / (lado - 7), n = lado - 7;
    const ux = [(t.direita.x - t.canto.x) / n, (t.direita.y - t.canto.y) / n];
    const uy = [(t.baixo.x - t.canto.x) / n, (t.baixo.y - t.canto.y) / n];
    const px = t.canto.x + (t.direita.x - t.canto.x + t.baixo.x - t.canto.x) * k;
    const py = t.canto.y + (t.direita.y - t.canto.y + t.baixo.y - t.canto.y) * k;
    let melhor = 0, sx = 0, sy = 0, peso = 0;
    const alcance = 0.16 * lado + 2;
    for (let i = -alcance; i <= alcance; i += 0.34) for (let j = -alcance; j <= alcance; j += 0.34) {
      const x = px + ux[0] * i + uy[0] * j, y = py + ux[1] * i + uy[1] * j;
      if (!b.em(x, y)) continue;
      let pontos = 0;
      for (let q = -2; q <= 2; q++) for (let r = -2; r <= 2; r++) {
        const esperado = Math.max(Math.abs(q), Math.abs(r)) === 1 ? 0 : 1;
        if (b.em(x + ux[0] * q + uy[0] * r, y + ux[1] * q + uy[1] * r) === esperado) pontos++;
      }
      if (pontos > melhor) { melhor = pontos; sx = sy = peso = 0; }
      if (pontos === melhor) { sx += x; sy += y; peso++; }
    }
    return melhor >= 22 ? [sx / peso, sy / peso] : null;
  }
  function amostrar(b, t, lado) {
    const p = q => [q.x, q.y], cantos = [[3.5, 3.5], [lado - 3.5, 3.5], [3.5, lado - 3.5]];
    const base = [p(t.canto), p(t.direita), p(t.baixo)];
    const quarto = [t.direita.x + t.baixo.x - t.canto.x, t.direita.y + t.baixo.y - t.canto.y];
    const opcoes = [];
    const a = lado > 21 && alinhar(b, t, lado);
    if (a) opcoes.push(perspectiva([...cantos, [lado - 6.5, lado - 6.5]], [...base, a]));
    opcoes.push(perspectiva([...cantos, [lado - 3.5, lado - 3.5]], [...base, quarto]));
    return opcoes.filter(Boolean).map(f => {
      const m = [];
      for (let y = 0; y < lado; y++) {
        const linha = new Uint8Array(lado);
        for (let x = 0; x < lado; x++) {
          let votos = 0;
          for (const [i, j] of [[0.5, 0.5], [0.35, 0.5], [0.65, 0.5], [0.5, 0.35], [0.5, 0.65]]) {
            const [u, v] = f(x + i, y + j);
            votos += b.em(u, v);
          }
          linha[x] = votos >= 3 ? 1 : 0;
        }
        m.push(linha);
      }
      return m;
    });
  }

  /* ---------- Conteúdo ---------- */
  const FORMATOS = Array.from({ length: 32 }, (_, d) => {
    let r = d << 10;
    for (let i = 14; i >= 10; i--) if (r & (1 << i)) r ^= 0x537 << (i - 10);
    return ((d << 10) | r) ^ 0x5412;
  });
  const MASCARAS = [
    (i, j) => (i + j) % 2, i => i % 2, (i, j) => j % 3, (i, j) => (i + j) % 3,
    (i, j) => (Math.floor(i / 2) + Math.floor(j / 3)) % 2, (i, j) => ((i * j) % 2) + ((i * j) % 3),
    (i, j) => (((i * j) % 2) + ((i * j) % 3)) % 2, (i, j) => (((i + j) % 2) + ((i * j) % 3)) % 2
  ];
  function formato(m) {
    const n = m.length;
    let a = 0, c = 0;
    for (let x = 0; x <= 8; x++) if (x !== 6) a = (a << 1) | m[8][x];
    for (let y = 7; y >= 0; y--) if (y !== 6) a = (a << 1) | m[y][8];
    for (let y = n - 1; y >= n - 7; y--) c = (c << 1) | m[y][8];
    for (let x = n - 8; x < n; x++) c = (c << 1) | m[8][x];
    let melhor = 4, achado = null;
    FORMATOS.forEach((f, d) => [a, c].forEach(lido => {
      let dif = 0;
      for (let e = f ^ lido; e; e &= e - 1) dif++;
      if (dif < melhor) { melhor = dif; achado = d; }
    }));
    return achado;
  }
  function reservado(n, versao) {
    const r = Array.from({ length: n }, () => new Uint8Array(n));
    const area = (x, y, w, h) => { for (let i = y; i < y + h; i++) r[i].fill(1, x, x + w); };
    area(0, 0, 9, 9); area(n - 8, 0, 8, 9); area(0, n - 8, 9, 8);
    const c = ALINHAMENTO[versao - 1], fim = c[c.length - 1];
    c.forEach(x => c.forEach(y => {
      if (!((x === 6 && y === 6) || (x === 6 && y === fim) || (x === fim && y === 6))) area(x - 2, y - 2, 5, 5);
    }));
    area(6, 0, 1, n); area(0, 6, n, 1);
    if (versao >= 7) { area(n - 11, 0, 3, 6); area(0, n - 11, 6, 3); }
    return r;
  }
  function ler(m) {
    const n = m.length, versao = (n - 17) / 4, f = formato(m);
    if (f === null) return null;
    const mascara = MASCARAS[f & 7], [ecc, ...gs] = BLOCOS[NIVEIS[f >> 3]][versao - 1], livre = reservado(n, versao);
    const palavras = [];
    let byte = 0, bits = 0, sobe = true;
    for (let x = n - 1; x > 0; x -= 2) {
      if (x === 6) x--;
      for (let k = 0; k < n; k++) {
        const y = sobe ? n - 1 - k : k;
        for (const c of [x, x - 1]) if (!livre[y][c]) {
          byte = (byte << 1) | (m[y][c] ^ (mascara(y, c) === 0 ? 1 : 0));
          if (++bits === 8) { palavras.push(byte); byte = bits = 0; }
        }
      }
      sobe = !sobe;
    }
    const blocos = gs.flatMap(([q, dados]) => Array.from({ length: q }, () => ({ dados, b: [] })));
    const maior = Math.max(...blocos.map(b => b.dados));
    let k = 0;
    for (let i = 0; i < maior; i++) blocos.forEach(b => { if (i < b.dados) b.b.push(palavras[k++]); });
    for (let i = 0; i < ecc; i++) blocos.forEach(b => b.b.push(palavras[k++]));
    const dados = [];
    for (const b of blocos) {
      const certo = corrigir(b.b, ecc);
      if (!certo) return null;
      dados.push(...certo.slice(0, b.dados));
    }
    return texto(dados, versao);
  }
  function texto(dados, versao) {
    let pos = 0;
    const pega = n => {
      let v = 0;
      for (; n; n--, pos++) v = (v << 1) | (((dados[pos >> 3] || 0) >> (7 - (pos & 7))) & 1);
      return v;
    };
    const ALFA = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:', saida = [], fim = dados.length * 8;
    const poe = s => saida.push(...new TextEncoder().encode(s));
    while (fim - pos >= 4) {
      const modo = pega(4);
      if (!modo) break;
      if (modo === 4) for (let q = pega(versao < 10 ? 8 : 16); q > 0; q--) saida.push(pega(8));
      else if (modo === 2) {
        let q = pega(versao < 10 ? 9 : 11);
        for (; q > 1; q -= 2) { const v = pega(11); poe(ALFA[Math.floor(v / 45)] + ALFA[v % 45]); }
        if (q) poe(ALFA[pega(6)]);
      } else if (modo === 1) {
        let q = pega(versao < 10 ? 10 : 12);
        for (; q > 2; q -= 3) poe(String(pega(10)).padStart(3, '0'));
        if (q === 2) poe(String(pega(7)).padStart(2, '0'));
        if (q === 1) poe(String(pega(4)));
      } else return null;
      if (pos > fim) return null;
    }
    return new TextDecoder().decode(new Uint8Array(saida));
  }

  function lerQR(img) {
    const b = binarizar(img);
    for (const t of trios(marcadores(b))) {
      const m = (raio(b, t.canto, t.direita) + raio(b, t.canto, t.baixo) + raio(b, t.direita, t.canto) + raio(b, t.baixo, t.canto)) / 4;
      const d = (Math.hypot(t.direita.x - t.canto.x, t.direita.y - t.canto.y) + Math.hypot(t.baixo.x - t.canto.x, t.baixo.y - t.canto.y)) / 2;
      const v = Math.round((d / m + 7 - 17) / 4);
      for (const versao of [v, v + 1, v - 1]) {
        if (versao < 1 || versao > 10) continue;
        for (const grade of amostrar(b, t, versao * 4 + 17)) {
          const r = ler(grade);
          if (r) return r;
        }
      }
    }
    return null;
  }
  global.lerQR = lerQR;
}(typeof window === 'undefined' ? globalThis : window));
