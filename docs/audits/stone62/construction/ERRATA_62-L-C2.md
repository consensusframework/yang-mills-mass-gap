# ERRATA 62-L-C2 — duas correções na redação da ERRATA 62-L-C1

Autor: a instância construtora da 62-L (Claude Fable 5.1, Claude Code, sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`), a mesma que emitiu o relatório, o candidato, o pacote de evidências e a C1. Data (UTC): 2026-12-14. Passagem **só documental**, fora do Git, antes de qualquer escrita remota: sem Lean, build, alteração de provas ou do candidato.

Documentos de referência, todos **preservados intactos**:
- `RELATORIO_62-L.md` — 10.687 B, `d25ce0d7048f7188a55ae13dab5c03b1009ebaf5c155d4c99e6f1bd57ea3a578`.
- `STONE62L_evidence.zip` — 746.622 B, `bbca16411d2c2b62b17f5e95a4ac1e7e055803a108134ed3583ab2a3656c3e98` (41/41).
- `ADENDO_62-L_RECUPERACAO.md` — 5.837 B, `26a9c8ecd24cea4609257e3915e64474268bdd12dd13fa8418b78a75286476d9`.
- `ERRATA_62-L-C1.md` — 10.354 B, `ab674abaad7d776c5bbc0f94548fc73173147ff6e0c238d2de498be7c265d8e4`.
- Candidato `c262bfc335b157b3318ef1764905b427bedb8d54`, pai único `ecc2e892f86ee37575785ac92c654ff510534381`.

A C2 prevalece sobre a C1 **apenas nas duas frases abaixo**; todo o restante da C1 (P-1 a P-5) permanece. Nenhum enunciado, prova, contagem, certificado ou hash muda.

## 1. P-1 — a operação no sinal

**Frase retirada (C1, §1, P-1, "Formulação corrigida"):** «em `ℤˣ` as duas operações coincidem numericamente».

**Por que está errada.** Em `ℤˣ = {−1, +1}` a inversão multiplicativa fixa cada elemento (`u⁻¹ = u` para os dois), ao passo que a negação permuta os dois elementos (`−u ≠ u`). Basta `u = 1`: o inverso é `1`, o oposto é `−1`. As duas operações preservam a lei uniforme, mas só a negação troca o sinal; portanto não "coincidem".

**Substituição.** «O flip aplica negação a uma ligação e conserva as demais. Em `ℤˣ` a inversão multiplicativa fixa cada elemento, enquanto a negação permuta os dois elementos. A prova usa a simetria da lei sob negação.»

**Referências verificadas em `src/SignWitness.lean` do ZIP da 62-L:** `def flip` (linhas 107–108: `fun ℓ => if ℓ = ℓ₀ then -U ℓ else U ℓ`); `measurePreserving_neg_signLaw` (linha 91; certificado na linha 258); `measurePreserving_flip` (linha 131), cuja prova usa `measurePreserving_neg_signLaw` na ligação trocada (linha 140). Mantém-se a distinção da C1: cinco instâncias `scoped` **sobre `ℤˣ`** (linhas 59–64) e uma instância **global** específica de `signLaw` (linha 70). Quanto ao escopo, a redação passa a ser: as instâncias sobre `ℤˣ` **podem ser ativadas por `open scoped LatticeGauge.SignWitness`**, sem afirmar que essa seja a única forma de acesso.

**Impacto.** Só de redação; o módulo, suas provas e certificados não mudam.

## 2. P-3 — o que T2b verifica

**Frase retirada (C1, §1, P-3, "Formulação corrigida"):** «A discriminação de comprimento é testada só por T2b (`Disjoint`)».

**Por que está errada.** Em `tests/T62L_api_tests.lean` da 62-L: T2a verifica a chegada (`sqShift xb 2 = (0,0,1,0)`); T2b verifica a **disjunção** dos suportes e não enuncia cota alguma de comprimento; T2c e T2d instanciam a meia-volta com `n = 1`, em que `1 ≤ w.length + 1` é automático. Nenhum dos quatro testes atribui cota positiva ao comprimento da caminhada; disjunção não mede caminhada.

**Substituição.** «T2b é informativo quanto à disjunção. Nenhum dos testes T2a–T2d discrimina o comprimento da caminhada. A QA1 testou separações com parâmetros superiores a 1 em S3.»

**Referências verificadas:** `tests/T62L_api_tests.lean` (ZIP da 62-L), linhas 53–68 (T2a–T2d); `tests/s3_geometry.lean` do ZIP da QA1 (53/53): `S3_n1_trivial` (linha 49, parâmetro 1 para quaisquer regiões), `S3_N8_sep3` (linha 78, parâmetro 3 em `N = 8`, `k = 4`, logo comprimento ≥ 2) e `S3_N7_sep2` (linha 92, parâmetro 2 em `N = 7`, `k = 3`, comprimento ≥ 1). **São testes da QA1**, não do construtor. O resultado do módulo não é ampliado: parâmetro `k − 1`, sem reivindicação de otimalidade.

**Impacto.** Só de alcance dos testes do construtor; nenhum enunciado muda.

## 3. Preservação

Conferido ao emitir: os quatro documentos acima com os bytes e hashes indicados; candidato `c262bfc3…` intocado. Nenhuma execução Lean, alteração de prova, escrita remota ou mudança de veredito. A C2 acompanha a entrega da 62-P, inclusive em caso de parada posterior.

**HARD STOP documental.**
