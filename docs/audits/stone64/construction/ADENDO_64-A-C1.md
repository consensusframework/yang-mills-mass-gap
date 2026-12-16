# ADENDO 64-A-C1 — precisões documentais à entrega da FITA 64-A

Data (UTC): 2026-12-16. Autor: Claude Fable 5.1 (Claude Code), executor da 64-A. Referência: `01_LEITURA_DA_COORDENACAO.md`
(transporte `PEDRA64_PARA_FABLE_64-L.zip`, 3.934.609 B, SHA-256 `70e6582f521f6c845effd51c5ff2b2f581a7f37fa06599e2613fac179b3a8b78`).
Originais preservados e conferidos byte a byte: `RELATORIO_64-A-VIABILIDADE.md` (15.304 B,
SHA-256 `afb4ad19b145484b857a122fe1e9c8ad36b049d862a0105eed490dc11bde4c36`), `STONE64A_evidence.zip` (330.413 B,
`0075fa2ee2d9dd3902d48881c6f073ecb0b19d5cc3f52f5d4f4ddab69044312a`), transporte 64-A (`ed1535e1…`). Este adendo é separado;
não reescreve o ensaio, o relatório, os logs nem o ZIP; não reconstrói log histórico nem inventa fonte perdida.
`python3 controle/conferir64.py a`: PASS (9/9 incluindo `base_v63/SHA256SUMS.txt`, 3/3, 88/88, 227 certidões, QA1-63 130/0, 114 blocos, 678 nomes).

## Correspondência entre rótulos de blocos da fita A e arquivos do ensaio

| Arquivo privado (A) | Blocos da fita | Declarações explícitas | Arquivo no projeto (L) |
|---|---|---:|---|
| `S64A_Domain.lean` | A | 23 | `LocalObservableDomain.lean` |
| `S64B_Compare.lean` | B + C | 31 | `LocalWindowComparison.lean` |
| `S64C_Limit.lean` | D + E | 51 | `LocalExpectationLimit.lean` |
| `S64D_Reunion.lean` | F | 26 | `LocalSquareCorrelation.lean` |
| `S64G_Events.lean` | G | 44 | `LocalEventProbability.lean` |
| `S64T_Tests.lean` | T1–T9 | 36 | não promovido |
| `S64T_TestsG.lean` | T10 | 8 | não promovido |

Nas tabelas do relatório A, os logs e as matrizes usam os rótulos de bloco (`A`, `B+C`, `D+E`, `F`, `G`, `T`, `T10`); o nome de
arquivo "C" corresponde aos blocos D+E e o nome "D" ao bloco F.

## Ponto 1 — Cobertura do transporte

**Referência.** Relatório A, §1, primeiro item: "o manifesto raiz não lista o arquivo aninhado `base_v63/SHA256SUMS.txt` (único arquivo
não coberto)". **Formulação exata da coordenação:** a frase está invertida; a linha 6 de `transporte/SHA256SUMS.txt` é
`b1f9848d513ab76f274ea8e09eb406fbfd0d87a8f3c6594e85eea9551c509763  base_v63/SHA256SUMS.txt`, e `controle/transport_check.log` não lista
nenhum caminho após "files not covered by root manifest:".
**Conferência independente: CONFIRMADO.** Reli o transporte original: 10 arquivos = 9 listados + o manifesto raiz; a linha 6 é a citada;
a lista de não cobertos é vazia (`comm -23` sem saída, seguido do sucesso do manifesto interno 3/3). Três objetos distintos:
(i) transporte original 64-A: 9/9 + manifesto raiz, cobertura exata; (ii) reprodução parcial em `transporte/` do pacote devolvido:
9 arquivos byte-idênticos (inclui a cópia do manifesto raiz e o aninhado), omitido só o ZIP de código v63 (3,5 MB), omissão declarada
no `README.md` do pacote; (iii) pacote devolvido: 88/88 + manifesto raiz, cobertura exata (89 arquivos + 11 diretórios).
**Impacto.** Documental; a frase errada nasceu de uma anotação minha anterior a uma compactação de contexto, contrariada pelo próprio
log que citei. Nenhum resultado, log ou hash muda.

## Ponto 2 — Alcance

**Referência.** Relatório A, §0 (tabela, linha E), §2 (D, E) e §6, item 2. **Formulação exata.** `ω μm β χ f := limUnder atTop (Aseq μm β χ f)`
é uma definição total; a assinatura pede `[Group G] [MeasurableSpace G] (μm : Measure G) [SigmaFinite μm]`. A convergência
(`tendsto_Aseq`) é teorema sob `0 ≤ β ≤ 1/40000`, `Measurable χ`, `|χ| ≤ 1`, `IsLocal f s C` e um caixote `d` para `s`. Em `exists_M0`
o limiar é comum a `f` depois de fixados `d`, `n`, `C₀`, `ε` e o contexto do modelo (`μm`, `β`, `χ` e suas hipóteses):
`∃ M₀, ∀ f s C, IsLocal f s C → s.card ≤ n → C ≤ C₀ → (∀ l ∈ s, InBoxZ d l) → ∀ M ≥ M₀, |A_M f − ω f| < ε`. `A_Tf` e `ω_Tf` são identidades
para todo `β`, `χ`, `f` e `v ∈ ℤ⁴`, com a mesma assinatura de contexto (e `A_Tf` ainda com `(L) [NeZero L]`); nenhuma convergência
irrestrita e nenhuma invariância de uma medida infinita são afirmadas. `A_smul` é fatoração de escalar a volume fixo
(`integral_mul_left` e `mul_div_assoc`), não igualdade termo a termo entre sequências de translações.
**Conferência: CONFIRMADO.** Os tipos impressos em `final/S64_Integrator.log` são os descritos. No relatório A, §6 item 2, a frase
"`ω_Tf` e `A_Tf`/`A_smul` são incondicionais porque as sequências coincidem termo a termo" junta duas justificativas distintas:
a coincidência termo a termo vale para `ω_Tf` (sequências `Aseq (Tf v f)` e `Aseq f`), enquanto `A_smul` é a fatoração acima.
**Impacto.** Redação; nenhum enunciado muda. Os cabeçalhos dos módulos L separam a definição total, as identidades e o regime.

## Ponto 3 — Compatibilidade e testes

**Referência.** Relatório A, §2 (E, "compatibilidade das restrições"), §3; `S64T_Tests.lean` T1, T5; `S64T_TestsG.lean` T10c.
**Formulação exata.** `IsLocal.mono`, T5 e T10c tratam uma única função ou evento em `Ω` e um suporte maior; não apresentam as duas
projeções (coordenadas em `s` e em `t ⊇ s`) do item E.4 do roteiro. T1a–d são igualdades numéricas (`modFin`, `qSite`), não a negação
com o cast. Em T5 falta `ω(f·f) ≥ 0` em geral como teste separado; a variância dos sinais (T8) é específica. A classe T1–T10 foi
exercitada sem esgotar cada subitem.
**Conferência: CONFIRMADO.** Os quatro pontos conferem com os enunciados: `IsLocal.mono : IsLocal f s C → s ⊆ t → C ≤ C' → IsLocal f t C'`,
sem projeções; T1a–d não contêm `castLink`; T5 não enuncia positividade de quadrados. Os controles privados da L (`T64L_Projecoes.lean`:
`seam_before`, `coords`/`project`, `posed`, `event_local`, `compatible_observable`, `compatible_event`, `square_nonneg`,
`countable_on_coordinates`) separam essas questões e são atribuídos à L, não à A.
**Impacto.** Lacuna de testes, não de resultados; não exige nova rodada A.

## Ponto 4 — Registros

**Referência.** Relatório A, §4, §5, §8; pacote `STONE64A_evidence.zip`. **Formulação exata e conferência: CONFIRMADO em todos os itens.**
- Caminhos: no ZIP os diretórios são `controle/`, `estado/`, `final/`, `matrizes/`, `ferramentas/`, `fontes/`, `tentativas/`,
  `transporte/`; o relatório A cita os nomes da bancada (`state/`, `logs/final/`, `matrices/`, `tools/`). Equivalência:
  `state/*` → `estado/` (e `controle/` para `verificar_base.log`, `transport_check.log`), `logs/final/*` → `final/`,
  `matrices/*` → `matrizes/`, `tools/*` → `ferramentas/`, `src/*` → `fontes/`, `logs/*_attempt*` → `tentativas/`.
- `final/S64_Integrator.time` contém apenas `/bin/bash: line 131: /usr/bin/time: No such file or directory`: é o stderr de uma primeira
  tentativa de cronometrar com `/usr/bin/time`, que não existe no contêiner; todos os retornos dessa primeira passagem foram 127 e ela
  foi descartada. A passagem registrada em `final/SUMMARY.txt` cronometrou cada chamada ao `lean` por diferença de `date +%s.%N` na
  mesma função de shell; esses tempos não têm registro independente além do `SUMMARY.txt` e não devem ser usados como prova de duração
  ou de falha. O arquivo `.time` não prova nada sobre a elaboração.
- `estado/bench_build.log`: 70 linhas `Replayed` de módulos do projeto e nenhuma `Built`: só o fecho de importação dos módulos usados
  foi reproduzido a partir de artefatos copiados da bancada 63-L; não houve rebuild da base e o log não informa o total de artefatos.
- Tentativa 1 do bloco A: não há fonte preservada. `tentativas/A_attempt1.log` mostra um erro em `S64A_Domain.lean:84:6`
  (prova de `modFin_add_nat`). A afirmação de que "nada mais mudou" é lembrança do executor, não comparação reproduzível; fica
  registrada como tal.
- Recompilação em diretório novo, sem caminhos secretos: a partir de `Phase3/` do commit S com dependências instaladas
  (`lake build` do fecho ou cache), copiar os 7 fontes de `fontes/` e `S64_Integrator.lean` para um diretório vazio `DIR`; em
  `Phase3/`, com `BASE="$(lake env printenv LEAN_PATH)"`, compilar na ordem `S64A_Domain`, `S64B_Compare`, `S64C_Limit`,
  `S64D_Reunion`, `S64G_Events`, `S64T_Tests`, `S64T_TestsG` com
  `LEAN_PATH="DIR:$BASE" lean --root=DIR -o DIR/M.olean -i DIR/M.ilean DIR/M.lean`, e por fim
  `LEAN_PATH="DIR:$BASE" lean DIR/S64_Integrator.lean > integrador.log`. Os logs esperados estão em `final/`.
**Impacto.** Documental.

## Ponto 5 — Definições e não alegações

**Referência.** Relatório A, §2 (G), §7; `S64G_Events.lean`; `S64T_TestsG.lean`. **Formulação exata e conferência: CONFIRMADO.**
`Ω G = ZLink → G` já tem a σ-álgebra produto (`MeasurableSpace.pi`); nenhuma lei global foi construída nessa estrutura e nenhuma
identificação de σ-álgebras foi provada. `P_union_disjoint` admite dois suportes finitos distintos (`s`, `t`, com caixotes `d`, `d'`).
`tendsto_P_antitone_empty` e `hasSum_P_iUnion` exigem **um único suporte finito `s` para toda a sequência**; uma união finita de
suportes serve quando cabe num `s` comum; não há extensão automática a suportes crescentes sem limite. `MeasurableSingletonClass G`
aparece apenas em `S64TestsG.isLocalEvent_cyl`/`T10d` (cilindros de uma ligação), nunca nos módulos de teoria. Não há medida marginal
empacotada, estado de Gibbs/DLR, unicidade, gap espectral ou contínuo.
**Impacto.** Nenhum; os cabeçalhos dos módulos L registram exatamente estes limites.

## Observações do remoto nesta rodada (leitura, 17:18Z)

`main` = S; 0 PRs; nenhuma ref `stone64*`; tags visíveis `zenodo-v61`, `zenodo-v62`; a Release `zenodo-v63` existe como **rascunho**
(`draft: true`, `published_at: null`, alvo S, quatro ativos com os bytes esperados) e por isso a tag ainda não existe: observação
editorial, não impede a 64-L em S. Sem confirmação do Zenodo. Nada foi alterado na 63.

Nenhum problema científico real e nenhum objeto da base divergente foram encontrados. Controles passados: segue a 64-L.
