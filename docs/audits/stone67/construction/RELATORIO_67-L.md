# RELATÓRIO 67-L · Construção local da Pedra 67 · "A memória das bordas"

**Fable construtor → Ju · 21/12/2026 · branch local `stone67`, um commit, pai único S66 · sem push, PR, CI remoto, tag, Release, DOI ou Zenodo. HARD STOP antes da QA1 e do Kimi.**

## Resumo para a Ju

O candidato da Pedra 67 está congelado localmente: **C = `b30f4bce1e16bf94736ee27aa0087c5a0901e72a`**, pai único **S66 = `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`**, árvore `fda7be630cdde4897bf193cc8c5284f27995ea00` (Phase3 `46445996…`, LatticeGauge `2bb69f71…`). Sete caminhos: seis módulos novos em `Phase3/LatticeGauge/` e a extensão de uma linha do `lakefile.toml`, todos 100644. As **220 declarações** vieram dos fontes finais da 67-A com os blocos de declaração **byte-idênticos** (220/220); só imports, cabeçalhos, comentários e inspeções mudaram. O rebuild limpo integral em cópia nova deu **152 Built / 0 Replayed, 0 erros, 114 blocos herdados iguais e 0 novos, 1.509 = 1.289 + 220 certidões**, nenhum `sorryAx`, nenhum axioma fora do trio. O leitor da coordenação passou nas quatro fases (`a`, `sonda`, `pontes`, `limpo`).

## 0 · Recepção e custódia

- Transporte `PEDRA67_PARA_FABLE_67-L.zip`: 5.829.931 B, SHA-256 `2ab327759ab1b8eae57b0ddf5d29d3edda1af4b4b2d13f46a29ee338502d3739`; CRC OK; manifesto 9/9 com cobertura exata. Os três originais conferem com os hashes fixados em `conferir67.py` e são **byte-idênticos aos meus entregáveis da 67-A** (relatório `60dcb502…`, evidências `024b7330…`, transporte de A `e4fcfff6…`). `conferir67.py a`: PASS.
- Remoto (só leitura, início 09:53Z e fim 10:31Z): `main` = tag `zenodo-v66` = S66; Release v66 publicada (4 ativos); run 563 `success`; 0 PRs abertos; **120 branches em todas as páginas, nenhuma `stone67`**; 22 tags, 18 Releases, nenhuma v67. Cópia nova e isolada: objeto S66 é commit, pais em ordem `6e3ae992…`, `626c29f0…`, raiz `6249764d…`, Phase3 `b047f9fe…`, LatticeGauge `fbede2a2…`; manifesto `c376bbe9…`, toolchain `v4.15.0`, 9 pins (Mathlib `9837ca9d…`), 146 fontes. Sem `stone67` local prévia.

## 1 · Adendo 67-A-C1

`ADENDO_67-A-C1.md` (entregável à parte) responde aos cinco grupos da leitura, tudo conferido nos originais: prefixo `107` explicado e verificado (contagem `grep -c` antes da cópia do log de C0, 108 nomes); três compilações distintas delimitadas (4 Built + 104 Replayed visíveis do projeto na bancada de A, 1.332 Replayed de Mathlib); releitura remota de A delimitada no tempo; redação substitutiva para as entradas de `HasLocalLaw` e para a abertura de F; mudança de forma adicional ∧ → ∩ (D1→D2) registrada; hipóteses de β no fliperama explicitadas. Nenhuma falha científica ou de identidade. Recontagens em `00_custodia/adendo_recontagens.txt`.

## 2 · Construção

| Módulo | Fontes 67-A | Decl. | Imports |
|---|---|---:|---|
| `WilsonCommonShare` | Common + Influence | 73 | `WilsonDLRSpec`, `WilsonSignResponse` |
| `WilsonLayerEstimate` | Layers | 41 | `WilsonCommonShare` |
| `WilsonBlockComparison` | Block + Geometry | 35 | `WilsonLayerEstimate` |
| `WilsonPinball` | Fliperama | 49 | `WilsonBlockComparison` |
| `WilsonDLRUniqueness` | Unique | 16 | `WilsonBlockComparison` |
| `WilsonSpatialCovariance` | Cov | 6 | `WilsonBlockComparison` |

Montagem por script (`07_ferramentas/assemble.py`) a partir de `01_fontes_finais/` de A: imports privados → `LatticeGauge.*`; cabeçalho `/- … -/` em inglês no padrão da 66 (arquitetura científica GPT Astra / Can; construção "Claude Code (constructor instance)", sem identificador inventado; base S66; crédito às adaptações dos protótipos `C2_Camadas`, `C3.absorb`, `C3.via_absorption` sem atribuir execução Lean à coordenação); as precisões do adendo incorporadas (quantificadores de `Pair`, `ι : Type`, limites de β, alcance da unicidade "no máximo uma" vs "exatamente uma", entradas de `HasLocalLaw` em D1 e F, frase de abertura de F conforme a coordenação); comentário de módulo de cada fonte retitulado sem marca de bancada; separador `## Part II` nos dois pares concatenados, com fechamento e reabertura do namespace e escopo de variáveis de cada fonte preservados; bloco `## Axiom certificates` com um `#print axioms` por nome (73/41/35/49/16/6 = 220). Nomes qualificados intactos em `LatticeGauge.LocalLimit.Ext.W66.S67` e `.Flip`. `N_eq_nbr` usa `Pato.nbr` da v66. Nenhuma dependência dos resultados gerais nos exemplos dos sinais; a unicidade não passa pela existência. Sem `sorry`, `admit`, axioma, `native_decide`, `set_option`, `unsafe` ou `implemented_by` no código nem nos comentários (`00_custodia/precommit_checks.txt`). `HasLatticeMassGap` intocado. Verificação A→L: 220 blocos de declaração idênticos e **zero linhas de código fora de imports/inspeções acrescentadas** (`08_matrizes/COMPARACAO_A_L.tsv`, `MATRIZ_DECLARACOES_67L.tsv` com posição em A e em L, origem, tipo e axiomas A = L em 220/220; `MAPA_NOMES_67L.md`).

## 3 · Controles dirigidos (fora da árvore)

1. **Build dirigido dos seis** na cópia `cand` com cache de origem declarada (oleans da bancada de A em S66 + cache Mathlib): rc=0, 6 Built, 0 erros, 0 avisos novos, 220 certidões nos módulos certos com as mesmas listas de axiomas de A (211 triplas, 6 {propext, Quot.sound}, 1 {propext}, 2 vazias) (`03_build_dirigido/`).
2. **`T67L_Tests.lean`** (os 67 testes de A, só imports trocados) contra os módulos promovidos, em diretório privado: rc=0, 0/0, 9 s. **`T67L_Sonda.lean`** contra eles e o olean privado dos testes: rc=0, 0/0, 224 s. `conferir67.py sonda`: **PASS, 299 nomes, tipos impressos e listas de axiomas iguais** aos de A. Assinaturas inspecionadas: idênticas às do integrador limpo de A (igualdade de impressão, não de termos). (`04_controles/`)
3. **Pontes P1–P9** contra produção, sem importar testes (`04_pontes/`). Primeira execução do original: rc=1, 5 erros, todos de **sintaxe** — a coordenação usou o identificador `hλ`, e em Lean 4 `λ` é palavra reservada (`fun`), logo `hλ` não é um nome (P1_out.log preservado). Cópia 2 (`hλ` → `hlam`, `repair.diff`, só P2 e P3): rc=0, 0/0, 9 nomes todos no trio; o leitor `pontes` tropeçou em formato (dentro do namespace `#check @P1` imprime o nome curto e a certidão o nome completo), divergência preservada em `reader_pontes_P2_divergence.log`. Cópia 3 (inspeções movidas para depois de `end`, nomes completos; `repair2.diff`; **enunciados e provas intactos**): rc=0, 0/0; `conferir67.py pontes`: **PASS**. Enunciados conferidos à mão contra a descrição da fita: P1 unicidade mista FixedOne/DLR; P2 `FixedOne ↔ DLR` com `Code`; P3 covariância para uma DLR qualquer por essa via; P4 bloco vs FixedOne em evento local; P5 limite para toda sequência de exteriores e blocos cobrindo `I_r`; P6 `|μ(E∩B) − μ(E)μ(B)| ≤ μ(E)|s|q^r` para E de `extσ` geral, direto de DLR, sem divisão; P7 `k ∉ I₂{i}`, `k ∈ I₃{i}`, `k ∉ directed two two Up Vm`; P8 as duas avaliações a 1/2 em β = 0; P9 `p − p′ = x(x·p + y(1 − p′))`. São controles externos da coordenação, não resultados anunciados pela árvore.

## 4 · Rebuild limpo e congelamento

- Nova cópia limpa em S66 (`clean`), **só o diff de índice dos sete caminhos aplicado** (`git apply --index`; diff `06fdc687…`), sem `.lake/build` do projeto (demonstrado), cache Mathlib por link declarado; `lake build` integral: rc=0, 1.118 s. Análise própria (`05_rebuild_limpo/ANALISE_LIMPO.txt`): **152 Built distintos / 0 Replayed** de LatticeGauge, 1.332 Replayed de Mathlib (separados); 0 erros; **114 blocos de aviso do projeto, multiconjunto idêntico ao log integral da QA1-66** (`7b8edfab…`, extraído do arquivo v66 do transporte de A), 0 nos novos módulos; **1.509 certidões = 1.289 herdadas (mesmo módulo, linha e axiomas, 1.289/1.289) + 220 novas** (nos módulos mapeados, mesmos axiomas do build dirigido e de A); `sorryAx` ausente; nenhum axioma fora do trio. `conferir67.py limpo`: **PASS 152/0; 114 blocos; 1509 nomes**.
- Censo nos fontes finais: 152 módulos, 52.821 linhas, **3.025 linhas de declaração pelo regex do README** (previsão confirmada), 1.509 `#print axioms` em arquivo, 2.398 linhas nos seis módulos. Pré-commit: `git diff --cached --check` limpo; modos 100644; manifesto, toolchain, `.github`, `docs`, `README` e as 146 fontes antigas intocados; única entrada não-100644 da árvore (`KPStratification.lean`, 100755) é preexistente em S66.
- **Commit único** `b30f4bce…`, pai `d0a907e8…`, identidade do ambiente `Claude <noreply@anthropic.com>`, trailers usuais; assinatura SSH **presente, não autenticada** (`%G?` = N, chave pública vazia). Bundle `stone67_candidate.bundle` verificado (requer S66); diff `git diff --binary --full-index --no-ext-diff --no-textconv S66 C` igual byte a byte ao diff de índice pré-commit. **Reconstrução** em terceira cópia limpa: mesmo SHA, pai, árvore, 7 arquivos e diff byte-idênticos; `fsck` limpo.
- Refs ao final: local `stone67` = C, `main` = S66; remoto `main` = `zenodo-v66` = S66, 0 PRs, nenhuma `stone67`. Bancada de A intocada.

## 5 · Limites

Tudo o que a fita exigiu fechou; nenhum alvo material ficou aberto. Limites a registrar: (i) o cache de dependências (Mathlib) foi reutilizado com origem declarada em todas as cópias; o projeto foi reconstruído do zero na cópia limpa; (ii) as pontes compilaram só após reparos de sintaxe/formato em cópia, com enunciados intactos; (iii) a igualdade exata `|N i| = 18` continua provada só nos exemplos (o núcleo usa `≤ 18`); (iv) a comparação de assinaturas da sonda é por impressão normalizada, não por igualdade de termos.

## Entregáveis

`ADENDO_67-A-C1.md`, `RELATORIO_67-L.md` (este), `STONE67L_evidence.zip` (71 arquivos, manifesto raiz 70/70 com cobertura exata e manifesto aninhado em `04_controles/`, CRC conferido em extração nova; adendo interno byte-idêntico; relatório fora para evitar ciclo de hashes), `stone67_candidate.bundle`, `stone67_candidate.diff`. Bytes e SHA-256 na mensagem.

**HARD STOP no objeto local.** Sem push, PR, CI remoto, workflow, tag, Release, DOI, Zenodo, repasse, QA1 ou Kimi.
