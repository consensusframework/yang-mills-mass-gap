# RELATÓRIO 64-L — Construção do candidato local da Pedra 64

Data (UTC): 2026-12-16. Executor: Claude Fable 5.1 (Claude Code). Fita: `00_FITA_64-L.md` do transporte `PEDRA64_PARA_FABLE_64-L.zip`
(3.934.609 B, SHA-256 `70e6582f521f6c845effd51c5ff2b2f581a7f37fa06599e2613fac179b3a8b78`; CRC limpo; manifesto raiz 10/10, cobertura exata).
Base **S = `509d79a3b75317bcdf9a197994815d8401d08571`** (Versão 63). **Candidato C = `5c3ac0a7b9845ae575121fe7ce633053c8462c09`**,
um único commit, pai único S, branch local `stone64`. HARD STOP no candidato local: nenhum push, PR, CI remoto, tag, Release, DOI, Zenodo,
QA1, documentação ou workflow alterados. O candidato **não está auditado**.

## 1. Etapa Zero e 64-A-C1 (executado)

- Originais em `originais/` byte-idênticos aos meus entregáveis e ao transporte 64-A (três hashes conferidos). `python3 controle/conferir64.py a`:
  PASS (9/9 incl. aninhado, 3/3, 88/88, 227 certidões A, QA1-63 130/0, 114 blocos, 678 nomes). Python 3.13.
- Clone isolado e limpo em S (`estado/git_initial.txt`): árvores raiz `0923e85a…`, `Phase3` `f39cd2bf…`, `LatticeGauge` `0029b3a1…`; 130 módulos;
  manifesto `c376bbe9…`; toolchain 4.15.0; nenhuma branch local preexistente; status limpo. Remoto (leitura, 17:18Z): `main` = S, 0 PRs,
  sem refs `stone64*`, runs 537/538 `success`; a **Release `zenodo-v63` existe como rascunho** (`draft: true`, alvo S, 4 ativos) e por isso a tag
  ainda não existe (observação editorial; L prosseguiu em S). Nada alterado na 63.
- **`ADENDO_64-A-C1.md`** emitido antes de qualquer edição: os cinco pontos da coordenação **confirmados** (cobertura invertida no §1 do
  relatório A — erro meu; alcance de `ω`/`exists_M0`/`A_Tf`/`A_smul`; lacunas de testes; registros — `.time`, 70 Replayed, fonte da
  tentativa 1 de A; definições e não alegações), com a correspondência blocos↔arquivos. Nenhum problema científico real.

## 2. O que entrou na árvore (6 caminhos, +1.797/−1)

| Fonte privada (A) | Módulo em `Phase3/LatticeGauge/` | Linhas | Declarações | `#print axioms` |
|---|---|---:|---:|---:|
| `S64A_Domain.lean` | `LocalObservableDomain.lean` | 204 | 23 | 23 |
| `S64B_Compare.lean` | `LocalWindowComparison.lean` | 375 | 31 | 31 |
| `S64C_Limit.lean` | `LocalExpectationLimit.lean` | 503 | 51 | 51 |
| `S64D_Reunion.lean` | `LocalSquareCorrelation.lean` | 276 | 26 | 26 |
| `S64G_Events.lean` | `LocalEventProbability.lean` | 438 | 44 | 44 |
| — | `lakefile.toml` (cinco globs acrescentados) | 1/1 | — | — |

Transformação (`ferramentas/promote.py`, determinística a partir das fontes finais de A): `namespace LatticeGauge` → `namespace LocalLimit`
(antes `S64`); imports privados → `LatticeGauge.<módulo>`; remoção dos 26 `#check` e 11 `#print axioms` exploratórios; **um `#print axioms`
por declaração explícita** ao fim de cada módulo, nome qualificado, coluna zero, pela seção da matriz de A (não por regex); cabeçalhos em
inglês no padrão da 63 (arquitetura científica GPT Astra / Can; construção Claude Fable 5.1; base S; pergunta; enunciado; o que é e não é
afirmado; higiene), separando a definição total de `ω` da convergência sob o regime, as identidades sem hipótese (`A_smul`, `A_Tf`, `ω_Tf`,
`restricted_g_eq`) e o regime `0 ≤ β ≤ 1/40000`, `χ` mensurável, `|χ| ≤ 1`. Corpos de A reutilizados **sem nenhuma correção de elaboração**.
Os 175 nomes, tipos, hipóteses, ordem de parâmetros e dependências preservados (sonda 227/227, §3). As cinco declarações do modelo de sinais
ficaram no quarto módulo com as instâncias `scoped` de `SignWitness` confinadas à seção. Nenhuma declaração de `S64Tests`/`S64TestsG` promovida.
Nenhum módulo de medida ou de projeções. Higiene dos cinco fontes (tokens de código): limpa; nenhum `set_option`/lint silenciado.

## 3. Testes em bancada externa (executado; `logs/testes/`, `matrizes/MATRIZ_TESTES_64L.tsv`)

Diretório privado novo, só com os controles; `LEAN_PATH` = privado + API instalada do candidato, sem módulos de A.
- `T64L_API.lean` (T1–T9, 36 declarações) e `T64L_API_G.lean` (T10, 8): corpos da coordenação sem edição, rc=0, 0 erros, 0 avisos.
- `T64L_Sonda.lean`: saída Lean pura, **227/227** tipos e certidões (174 com `@`, 53 sem); `conferir64.py sonda`: **PASS — tipos impressos e mapas
  iguais aos de A após a renomeação**, nenhum nome com divergência; os 175 tipos do núcleo coincidem com os de A sem testemunha circular
  (comparação textual do log da sonda com o log do integrador de A, ambos preservados).
- `T64L_Projecoes.lean`: tentativa 1 com 1 erro de elaboração (`measurable_pi_apply ⟨i.val, h i.property⟩` sem tipo esperado em
  `measurable_project`) e 2 avisos (binders `U V` não usados em `posed`); corrigido em cópia, alvos inalterados: rc=0, 0/0. Fecha
  `seam_before` (o cast 8→9 **antes** da recentragem é falso na costura: negação por `decide`), `coords`/`project`, `direct_via_larger` (rfl),
  mensurabilidade, `posed` (domínio local do levantamento), `event_local`, `compatible_observable`/`compatible_event` (igualdade direta e via
  projeção, por redução, válida fora do regime), `square_nonneg` (`0 ≤ ω(f·f)` geral), `countable_on_coordinates` (`HasSum` para pré-imagens
  de eventos disjuntos nas coordenadas).
- `T64L_Extra.lean` (executor): `two_liftings_same_limit` — combina `posed`, `measurable_project`, `exists_box` e `tendsto_Aseq` e escreve as
  duas convergências (levantamento por `s` e por `t ⊇ s`) ao **mesmo** valor `ω`; `two_liftings_local`; `IsLocal.Tf` com `v = (1, −2, 0, 3)` e
  suporte `+v` (geral, concreto por `decide`, semântica por `rfl`). Tentativa 2 com 3 avisos de lint; tentativa 3: 0/0.
- `T64L_Inspecoes.lean`: 17/17 declarações extras com `#check @` e `#print axioms`, todas em subconjuntos do trio. Nenhum controle entrou no projeto.
- **Fronteira do G registrada**: a passagem de eventos nas coordenadas para `Ω` por pré-imagem é um uso da API; não há `Measure`, e nada se
  estende a suportes arbitrariamente crescentes. Estes testes são de L, não de A.

## 4. Critérios antes do commit (executado)

- Build dirigido dos cinco módulos (`logs/dirigido/`): 5 Built / 70 Replayed (fecho), 0 erros, **0 avisos nos arquivos novos**, 175 certidões novas.
- **Rebuild limpo integral** da cópia isolada (`rm -rf .lake/build`, cache de dependências mantido, sem `lake update`; 17:29–17:41Z, rc=0):
  **135 Built únicos / 0 Replayed**, `Build completed successfully.`, 0 erros, 853 certidões.
  `conferir64.py limpo`: **PASS 135/0; 114 blocos; 853 nomes = 678 anteriores + 175 do núcleo**.
  Leitor independente (`ferramentas/compare_warnings.py` → `estado/compare_warnings.json`): 114 blocos de aviso integrais, **multiconjunto
  idêntico** ao baseline QA1-63 (0 só-base, 0 só-novo), 0 avisos nos módulos novos; 678 herdados com **posição e lista idênticas**;
  175 novos com módulo e lista iguais às de A; histograma novo: tripla 156, `{propext, Quot.sound}` 11, vazio 7, `{propext}` 1; todas as
  853 listas em subconjuntos do trio; sem `sorryAx`. Baseline: `build_full_clean.log` da QA1-63 (`41423b64…`) do pacote `0c46d7c1…` em S.
- Contagens pelo método textual do README (`estado/counts.txt`): **2.370** linhas de declaração (2.195 em S + 175), **45.696** linhas
  (43.900 + 1.796), 135 módulos, 853 `#print axioms` em arquivo. Não se somaram os 3 comandos do CI.
- Diff, modos (100644 nos cinco novos), manifesto e pins inalterados (`c376bbe9…`), toolchain e `.github` inalterados, imports conferidos.

## 5. Commit, bundle e reconstrução (executado)

| Item | Valor |
|---|---|
| Commit C | `5c3ac0a7b9845ae575121fe7ce633053c8462c09`, pai único S, autor/committer `Claude <noreply@anthropic.com>`, trailers habituais |
| Árvores | raiz `2f52117563b350ea800c128d5dd957669c04e00c`; `Phase3` `f20112d9579dec14f364723a119e3d856aa658b9`; `LatticeGauge` `eb9e5128afd95dab637b589eb24e4a679ce74256` |
| Caminhos | 6 (5 A, 1 M), numstat 1.797/1 |
| Assinatura | cabeçalho `gpgsig` (SSH) **presente, não autenticado** (`verify-commit` sem `allowedSignersFile`) |
| Bundle | `git bundle create stone64_candidate.bundle 509d79a3…..stone64`; `verify` OK; contém `refs/heads/stone64` = C; exige S |
| Diff | `git -c core.pager=cat diff --no-color --no-textconv --no-ext-diff 509d79a3… 5c3ac0a7…` |
| Reconstrução | segunda cópia limpa em S + `fetch` do bundle: SHA = C, três árvores iguais, 6 arquivos byte-idênticos, diff byte-idêntico, modos 100644 |
| Refs finais | local `stone64` = C; remoto `main` = S, 0 refs `stone64*` (nada enviado) |

## 6. Pontos de atenção honestos

1. O cache de dependências foi reutilizado por link simbólico para o `.lake/packages` de uma bancada anterior com o **mesmo manifesto**; só os
   artefatos do projeto foram removidos para o rebuild limpo. Os avisos de Mathlib replayed no log dirigido são do cache, não dos arquivos novos.
2. Duas correções de elaboração nos controles **da coordenação** (cópia, alvos intactos) e uma rodada de lint nos meus extras; nenhuma na produção.
3. Nenhuma revisão independente é reivindicada: QA1 e Kimi virão sobre C.

## 7. Entregáveis

`ADENDO_64-A-C1.md`, `RELATORIO_64-L.md` (este, externo ao pacote), `STONE64L_evidence.zip`, `stone64_candidate.bundle`, `stone64_candidate.diff`
(bytes e SHA-256 na mensagem de entrega). Originais preservados. **HARD STOP.** Próxima decisão: Ju e coordenação, antes da QA1 e do Kimi.
