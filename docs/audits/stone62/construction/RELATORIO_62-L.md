# RELATÓRIO 62-L — construção local: periodicidade no toro, testemunha ±1 e separação antes da meia-volta

Instância construtora (Claude Fable 5.1, Claude Code), sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`. Data: 2026-12-12 (UTC). Candidato **local** para QA1; nenhum push, PR, mudança de workflow, publicação ou Pedra 63. **Veredito do construtor: obrigações principais cumpridas; extensão curta também elaborada.** O candidato não está aprovado — aguarda a QA1 e a leitura da coordenação.

## 1. Etapa Zero (antes de editar)

- Transporte `PEDRA62_PARA_FABLE_62-L.zip` (39.226 B, `1906f916…a8f8`): `SHA256SUMS.txt` 3/3 OK. Anexos byte-idênticos aos entregáveis da 62-A: `RELATORIO_62-A-VIABILIDADE.md` 12.684 B `b4ab89f7…5101`; `STONE62A_evidence.zip` 31.837 B `4336f8cd…3480`, CRC íntegro, 21 entradas, manifesto interno **17/17** com cobertura exata.
- Remoto em leitura (antes e depois, listagens congeladas e idênticas): `HEAD` = `main` = `ecc2e892f86ee37575785ac92c654ff510534381` = tag `zenodo-v61`; `Zenodo-v60` → `3c91be1c…`; `stone61`/`stone61-doc` preservadas; **0 PRs abertos; nenhuma ref `stone62`** local ou remota (nenhum trabalho de outra instância).
- `Phase3/` da base = `f7e04518e81d134771fc453f3b8e10b4b9e29640`; manifesto `c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227`; **9/9** revisões das dependências iguais ao manifesto; Lean 4.15.0 (`11651562caae`), Lake 5.0.0-1165156, `Phase3/lean-toolchain` = `leanprover/lean4:v4.15.0`. Branch local `stone62` criada **expressamente de `ecc2e892…`** (o HEAD do ensaio da A era o pai documental `4bb43bdc…`, de mesma `Phase3/`).

## 2. O que foi promovido (origem na 62-A; tudo recompilado agora)

Três módulos novos em `Phase3/LatticeGauge/` e três globs em `Phase3/lakefile.toml` (único arquivo preexistente alterado, +1/−1). O integrador e os ensaios da A **não** foram duplicados; os testes ficam fora da árvore. `shift`, `translate` e `HasLatticeMassGap` publicados são usados, não redefinidos.

| Módulo | Linhas | Decl. reais | Regex README | `#print axioms` | SHA-256 | Blob |
|---|---:|---:|---:|---:|---|---|
| `TorusPeriodicity.lean` (P) | 222 | 12 | 12 | 12 | `0d2c73474731ef71e979321c382ca6930a43d09dbe34945237785e1c6bd71217` | `9914283660a6504f6f08d5ed72a9be436858ed02` |
| `ShiftedSquareSeparation.lean` (G + aplicação + extensão) | 479 | 41 (6 `abbrev`) | 41 | 35 | `a312bc2bac8f8e895cdc8101cc621a8b15f1e0715efddc68e6e48775f07d7cff` | `5ef6516c93eae89b2c1ffae868c877b9b3c24fa4` |
| `SignWitness.lean` (W) | 274 | 29 (5 `scoped instance`) | 24 | 29 | `502a61f96efe3b3ecfb728ddb01d7e792f367a2f3e6f0e10703c2913c68f1d91` | `6b04549cf416719a7c7f4c99c3b533b010143991` |

Total: **82 declarações** (63 `theorem`, 6 `def`, 1 `noncomputable def`, 1 `instance`, 5 `scoped instance`, 6 `abbrev`); **76 comandos `#print axioms`** (os 6 `abbrev` não têm comando, como na Pedra 61); **77** linhas pela regex do README (ela lê os `abbrev` e não lê `scoped instance`). Três contagens distintas, todas registradas; o método não foi alterado. Matriz: `evidence/62_DECLARATION_MATRIX.tsv` (kind, linha, regex, comando, certificado do rebuild limpo por item).

- **P** (`LatticeGauge.TorusPeriodicity`): `shift_iterate_self`, `translate_iterate_apply` (orientação), `translate_iterate_self`, `translate_iterate_add_mul_self` (todo resíduo, toda volta), `truncatedCorrelation_translate_periodic`, `hasLatticeMassGap_iff` (`↔ 0 < m ∧` nulidade de todas as correlações quantificadas), `not_hasLatticeMassGap_of_variance_pos` (variância positiva de um observável de Wilson **do predicado**, na instância).
- **W** (`LatticeGauge.SignWitness`): instâncias mensuráveis de `ℤˣ` como **`scoped instance`** (escopo explícito `open scoped LatticeGauge.SignWitness`; nada instalado globalmente), `signLaw` uniforme (probabilidade provada), `β = 0`, `signChar`; `measurePreserving_flip` (inversão de uma ligação, `measurePreserving_pi`), `wilsonLoop_sqLoop_flip` (ímpar; usa `2 ≤ N`), média 0, segundo momento 1, variância 1 (`truncatedCorrelation_sqLoop_self`); `not_hasLatticeMassGap_signs` (`2 ≤ N`, todo `m`) e `not_hasLatticeMassGap_signs_four` (`N = 4`, origem). O cálculo de variância fornece apenas c(0) = 1; c(1) não é atribuído a ele.
- **G e aplicação** (`LatticeGauge.ShiftedSquareSeparation`): quadrado `sq y = (y,0,1)`, cópia `sqShift x k` na direção 2, qualquer sítio; `plaqLinkSet_shift`, `sqSupport_shift_iterate`, `wilsonLoop_sqLoop_translate_iterate` (segundo loop sob a translação real); `sqSupport_disjoint` (`0 < k < N`); `walkBarrierSeparated_sq` (`2k ≤ N` → `k − 1`), `walkBarrierSeparated_sq_half` (meia-volta) — sem disjunção nem separação como hipótese; `dependsOnlyOn_sqLoop(_translate)`, `abs_wilsonLoop_le_one`; `abs_truncatedCorrelation_sqLoop_le` (v50 aplicada, `1 ≤ k`, `2k ≤ N`, `0 ≤ β ≤ 1/40000`, hipóteses analíticas da assinatura). A perda de uma unidade **não** é afirmada ótima (docstring).
- **Extensão curta (elaborada, registrada à parte):** `supportLinkFinset_sq`, `card_supportLinkFinset_sq_le` (`≤ 4`) e `abs_truncatedCorrelation_sqLoop_le_uniform`: `|corr| ≤ 3·exp(48/113)·exp(−(k−1)/2)`, constantes independentes de `N`, `x`, `k`. Sem loops arbitrários, U(1), volume infinito ou contínuo.

## 3. Testes (fora da árvore) e builds

- `tests/T62L_api_tests.lean` importa a API proposta: T1 (`N = 4`, sinais: c(0) = 1, c(4) = c(0) = 1 pela periodicidade, `(translate 2)^[4] U = U`, refutação para todo `m`); T2 (separação em `k = 2 = N/2` com a origem `(0,0,3,0)` que **atravessa a borda** — `sqShift = (0,0,1,0)` — disjunção e `WalkBarrierSeparated … 1`; e a origem `0`); T3 (**por que `k = 4` é excluído**: `sqShift x 4 = x`, suportes coincidem, `¬ Disjoint`; a hipótese `k < N` não pode cair); T4 (cota uniforme instanciada em `N = 10`, `k = 5`); **19 `#check @`** com as assinaturas completas (`evidence/signatures_checked.txt`, lidas pelo próprio Lean). Tentativa 1: 10 erros de elaboração (resolução de `translate` pela abertura de namespaces, um `decide` supérfluo, `Set.disjoint_self` inexistente) — fonte preservado em `tests/T62L_api_tests_attempt1.lean.txt`; tentativa 3 final: rc=0, 10 certificados (matriz `evidence/62_TEST_MATRIX.tsv`).
- **Build dirigido** (3 tentativas): rc=0 nas três; as tentativas 1–2 acusaram lints de variável de seção não usada nos módulos novos (6, depois 3, em cascata), corrigidos **sem silenciar linters** por reestruturação de seções e `omit` de escopo; tentativa 3: **0 avisos nos módulos novos**, 0 erros.
- **Rebuild limpo do projeto** (3 execuções, `.lake/build` removido antes de cada; a final `build_full_clean.log` `263c8ed5339e0057bfc6dc63ed47abce7988edab98972c238163b4e2700fbe6c`, 23:28:26Z → 23:38:58Z): rc=0; **125 Built / 125 nomes / 0 Replayed** no projeto (122 + 3); dependências 0 Built / **1.332 Replayed** (compiladas da fonte nesta bancada na 60-L; reaproveitadas); 0 erros; manifesto idêntico antes/depois. **509 saídas `#print axioms`** = 507 listas + 2 `does not depend on any axioms` (`c3`, `cd`): as 433 antigas todas `[propext, Classical.choice, Quot.sound]`; as 76 novas: 55 com os três, 18 `[propext, Quot.sound]`, 1 `[propext]`, 2 sem axiomas — todas subconjuntos dos três admissíveis; **nenhum `sorryAx`**; 165 listas multilinha recompostas. Avisos: **114 blocos de projeto, multiset idêntico à baseline QA1-61** (`63b624ec…402d`, autenticada), 113 pares file:line, **0 nos módulos novos**; os 4.599 blocos de dependências são os replays da bancada (baseline da QA1: 0, por cache), como na 61-L.
- Higiene: 0 `sorry`/`admit`/`native_decide`/`axiom`/`set_option`/`unsafe`/`implemented_by` nos fontes.

## 4. Contagens reais (método do README, no candidato)

| | v61 | candidato |
|---|---:|---:|
| módulos | 122 | **125** |
| linhas Lean | 40.808 | **41.783** |
| linhas de declaração (regex) | 1.949 | **2.026** (+77) |
| comandos `#print axioms` | 433 | **509** (+76) |

## 5. Candidato congelado

| Campo | Valor |
|---|---|
| Commit | **`c262bfc335b157b3318ef1764905b427bedb8d54`** |
| Pai único | `ecc2e892f86ee37575785ac92c654ff510534381` |
| Árvore raiz / `Phase3/` / `LatticeGauge/` | `ae040ff826ac1570be094118a494f08ea264d0fd` / `0c19bd132e64824e01b9a2048cb6f3d93e51b0b1` / `4234b50e59bc7eee2da3b03c9eba564385ee911f` |
| Identidade | `Claude <noreply@anthropic.com>`, `gpgsig` (SSH) presente, trailers `Co-Authored-By` / `Claude-Session` |
| Diff base → candidato | 4 caminhos, +976/−1 (3 módulos novos + lakefile) |
| Bundle | `stone62_candidate.bundle`, 15.102 B, `d0de268ed963c9f47b704a5cb838e0b20ba717d530a3229c9f449da54117fefb`; `git bundle verify` OK; reconstruído em checkout separado: mesmo SHA, mesma `Phase3/`, três módulos byte-idênticos |
| Diff | `stone62_candidate.diff`, 55.796 B, `0347beddfd30dd8040c026c1484420519bd9a903aea608c6bf5dfa4f84748630` |

Branch `stone62` existe apenas localmente; a ref remota não existe antes nem depois (registrado desde já, cf. errata 61-L-C1).

## 6. Entregáveis

- `STONE62L_evidence.zip`: **746.622 B**, SHA-256 `bbca16411d2c2b62b17f5e95a4ac1e7e055803a108134ed3583ab2a3656c3e98`; 49 entradas = 42 arquivos + 7 diretórios; manifesto interno `SHA256SUMS_62L.txt` 41/41 sem auto-inclusão. Conteúdo: `src/` (3 módulos + lakefile), `tests/` (roteiro final e tentativa 1), `logs/` (3 builds dirigidos, 3 rebuilds limpos, 3 logs de testes, instantes, manifestos antes/depois, baseline QA1-61), `git/` (bundle, diff), `evidence/` (etapa zero, ambiente com 9/9 revisões, contagens, matrizes de declarações e testes, blobs, hashes dos módulos, certificados do rebuild limpo, assinaturas conferidas, remoto antes/depois, comandos, fita e manifesto de transporte), `tools/` (3 scripts).
- `stone62_candidate.bundle` e `stone62_candidate.diff` também avulsos (mesmos bytes do pacote).
- `RELATORIO_62-L.md`: este arquivo (bytes/hash informados fora dele).

## 7. O que veio da A e o que foi obtido agora

Da A: os enunciados e as provas de P, W, G e da aplicação (ensaios `T62A_*.lean`, log `All_attempt2.log`). Agora: a promoção em três módulos com cabeçalhos, docstrings e certificados por declaração; as instâncias de `ℤˣ` em escopo explícito; a **extensão** (`card ≤ 4` e cota uniforme `3·e^{48/113}·e^{−(k−1)/2}`); os testes externos T1–T4 com borda atravessada e a exclusão de `k = 4`; a eliminação dos lints; o rebuild limpo com baseline; o commit, o bundle e sua verificação.

HARD STOP. Candidato para Ju e QA1 independente; a fita da janela comum segue na fila, para bancada separada.
