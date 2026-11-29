# RELATÓRIO 61-QA1 — reprodução independente em Lean da Pedra 61 (quociente métrico e descida do funcional)

Data (UTC): 2026-11-29. Alvo: candidato `bbff85082a694d9ca136b488e6d1a6973002c1bf` (`stone61`), pai único `3c91be1c44033638c9fd002ba6684ca5c736f10e` (tag `Zenodo-v60`).

## 0. Veredito

| Eixo | Veredito | Base |
|---|---|---|
| Custódia | **PASS** | manifestos externo 14/14 e interno 38/38; candidato reconstruído pelo bundle sobre o pai exato; diff byte-idêntico; base e grafia da tag lidas no remoto |
| Execução | **PASS** | rebuild limpo próprio: 122 Built únicos / 0 Replayed, 0 erros, 114 avisos = baseline QA1-60, 0 no módulo novo, 433 certidões padrão |
| Matemática | **PASS** | os cinco eixos da fita reobtidos por testes próprios; nenhum defeito encontrado |
| Documentação | **PASS, com uma imprecisão a corrigir no relatório do construtor** | contagens reproduzidas; a frase do §1 do 61-L sobre refs `stone61` está errada quanto à branch local (§6) |
| **Global** | **PASS NO ESCOPO** | a imprecisão é do relatório 61-L, não do candidato |

Nada essencial ficou sem executar. O veredito vem do meu rebuild, da leitura integral do módulo e de testes escritos por mim antes de abrir a pasta `SEGUNDA_PASSAGEM`.

## 1. Identidade, exposição e modalidade

- Auditor: Claude, modelo configurado na sessão `claude-fable-5-2` (o modelo que atende cada turno pode diferir); sessão `session_01KpRqfAYRvBbhSFLQNwVLmV`, a mesma que emitiu a 60-QA1. O construtor declara Claude Fable 5.1, sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`. Mesma família de modelos; outra instância.
- **Não é auditoria cega.** Exposição anterior: auditei as Pedras 52–60 e conheço a API da 59 e da 60. Antes do meu build li a fita, `CUSTODIA.md`, `RECONSTRUIR.md`, o módulo e a mensagem do commit; a fita e a mensagem do commit já trazem os números de referência do construtor (122/0, 114, 433, 22).
- Não vi o parecer do Kimi sobre esta pedra.
- Primeira passagem concluída e congelada em `PRELIMINARY_CONCLUSIONS_first_pass.md` (2026-11-29T11:03:23Z) antes de abrir `SEGUNDA_PASSAGEM`. Até então, daquele material, só calculei hashes e listei nomes de arquivos.
- Somente leitura sobre o candidato: nenhuma edição, commit, push, PR, tag, Release ou Zenodo. Push desabilitado no clone. Nenhum olean do construtor foi usado.

## 2. Custódia

| Item | Referência | Observado |
|---|---|---|
| ZIP de transporte | — | 2.672.533 bytes, SHA-256 `53cdca76c87648ea9318fab80ca2de7fa1c7b98a2b74755af554f4e19c436d7c`; 15 arquivos, CRC OK, caminhos seguros |
| `MANIFESTO_SHA256.txt` | sem auto-inclusão | 14/14, cobertura exata |
| `STONE61L_evidence.zip` | 291.814 B, `682b476f…a0f1` | igual; 47 entradas (39 arquivos + 8 diretórios), CRC OK, caminhos seguros |
| `SHA256SUMS_61L.txt` | 38/38 | 38/38, cobertura exata, sem auto-inclusão |
| Cinco cópias avulsas | = internas | fonte, bundle, diff e duas matrizes idênticos às cópias internas |
| `RELATORIO_61-L.md` (em bytes) | 10.282 B, `03d6888c…a77f` | igual |
| Matrizes do construtor | `2658cd6e…` / `7f128285…` | iguais |
| Bundle | 6.639 B, `a7fb7b8b…d7e5` | igual; `git bundle verify` OK |
| Diff | 28.463 B, `3db2ec2f…971b` | igual, e o diff reproduzido é **byte-idêntico** |
| Candidato / pai único | `bbff8508…` / `3c91be1c…` | iguais |
| Árvores raiz / Phase3 / LatticeGauge | `732c5d47…` / `f7e04518…` / `0470c487…` | iguais |
| Módulo novo | blob `fa518c67…`, 100644, 18.928 B, 335 linhas, `fc8218c6…ecf6` | igual |
| Lakefile | blob `3eab9b4b…`, 100644, +1/−1 | igual; a única mudança é o glob acrescentado ao fim |
| Total do diff | +336/−1 em dois caminhos | igual; `git diff --check` limpo |
| 121 módulos anteriores | intactos | árvore de `LatticeGauge` idêntica à da base, fora o arquivo novo |

Remoto, lido hoje sem escrita: `refs/heads/main` = `refs/tags/Zenodo-v60` = `3c91be1c…`; a tag existe com **Z maiúsculo**; nenhuma ref `stone61` remota. Usei o meu clone autêntico para o pai; conferi também o pack auxiliar da coordenação, que dá a mesma árvore `013189b8…` e o mesmo objeto de commit do pai.

Assinatura: o commit traz `gpgsig` SSH, mas `git verify-commit` falha por falta de `allowedSignersFile`. Registro a **presença** da assinatura; a identidade do signatário **não foi autenticada**.

## 3. Execução

Bancada: o mesmo contêiner da 60-QA1. Lean 4.15.0 (`11651562caae`), Lake 5.0.0. Manifesto `c376bbe93b56fd85fde0a790889f721c578e2a710c300de77b9de8a0c8dc1227` igual antes das dependências, antes e depois do build; sem `lake update`. Dependências: `.lake/packages` copiado do worktree da 60-QA1 desta bancada (cache comunitário da Mathlib baixado em 22/11), 9/9 revisões iguais ao manifesto, todas limpas; não foram compiladas do fonte. Sem oleans prévios do projeto.

Build: um único `lake build` integral em `Phase3`, 10:46:40Z → 11:00:40Z, saída 0, 840 s. Log com SHA-256 `63b624ecc13917499cf4ead27479f1f4ac36fc637fee175f002a86f96042402d`.

| Medida | Referência | Observado |
|---|---|---|
| Módulos do projeto | 122 Built / 0 Replayed | 122 Built, 122 únicos, 0 Replayed |
| Dependências | contadas à parte | 0 Built / 0 Replayed |
| Erros | 0 | 0 |
| Avisos do projeto | 114 herdados | 114 = 114, multiconjunto de blocos integrais igual à baseline; 113 pares arquivo:linha |
| Avisos no módulo novo | 0 | 0 |
| Certidões | 433, 22 do módulo novo | 433 saídas, 433 nomes únicos (3 com apóstrofo), 153 multilinha recompostas, 22 do módulo novo |
| Axiomas | `propext`, `Classical.choice`, `Quot.sound` | todas exatamente essa lista; 0 `sorryAx` |
| Oleans | — | 122, nenhum anterior ao início |

Baseline QA1-60 extraída da base: manifesto da pasta `docs/audits/stone60/` 12/12; `QA1_60_evidence.zip` com SHA `bf966c2f…d899` e manifesto interno 39/39; log `69302a21…8e38`, como em `CUSTODIA.md`.

Higiene do módulo (código, linhas 102–335; o cabeçalho é comentário): 0 ocorrências de `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by`, `set_option`, `maxHeartbeats`, `partial`, `nolint`, `@[simp]`, `example`, `#check`, `#eval`. Quatro `omit … in`, nas linhas 180, 188, 195 e 201.

Contagens pelo método do README: candidato 122 módulos / 40.808 linhas / 1.949 linhas de declaração / 433 comandos; base 121 / 40.473 / 1.927 / 411.

## 4. Matemática

Li as 335 linhas. Os testes próprios estão em `tests/` (R0–R5 e R5x), importam a API final e não copiam os exemplos do construtor. Todos os positivos fecham com saída 0, 0 avisos e certidões padrão. As assinaturas elaboradas das 23 declarações estão em `tests/r0_certificates.log`; a coluna "declarações usadas" da minha matriz de testes diz o que cada teste realmente invocou.

**1. Equivalência.** Reobtive "classes iguais ⟺ fatores efetivos iguais em todo polímero" e "⟺ dist = 0" a partir da Mathlib e do `minCost_eq_zero_iff` da 59, sem os teoremas da 61. Par explícito: perfil constante 1/2 e perfil que vale 1/2 nos polímeros que tocam R e 1 nos demais — mesma classe, perfis crus distintos. **η₀ : Polymer N é, sim, um parâmetro usado para distinguir as funções**: com um polímero fora de R os perfis diferem; sem polímero nenhum as duas funções coincidem (provei os dois lados). O par não afirma que exista polímero.

**2. Métrica.** A instância encontrada por inferência é a do candidato e é a da Mathlib (`rfl`). Usei um lema que exige `MetricSpace` (`eq_of_dist_eq_zero`). A distância das classes é exatamente o `minCost` da 59 (prova própria por `dist_mk`). A invariância por troca de representantes nos dois argumentos foi provada sobre o custo dos próprios representantes, só com a cota de quatro pontos da pseudométrica da 60 — não apenas a equivalência dos zeros.

**3. Descida sem hipóteses analíticas.** `classFunctional`, a avaliação em representantes e a igualdade com `profileExpectation` elaboram com β, χ, f, s gerais num arquivo em que G só tem `Group G` e `MeasurableSpace G`. Estruturas que continuam necessárias: `NeZero N`, `Fintype (Site N)`, `Group G`, `MeasurableSpace G`. As quatro omitidas: `MeasurableMul₂ G`, `MeasurableInv G`, `SigmaFinite μm`, `IsProbabilityMeasure μm`. A boa definição vem da identidade algébrica da 60 (`functional_eq_of_dist_eq_zero`): minha descida própria coincide com a do candidato por `rfl`. Um valor escalar isolado não determina a classe: com Cf = 0 o funcional é constante no quociente enquanto existem classes distintas (R5C, sob hipóteses).

**4. Estimativas.** Reconstruí as duas cotas em classes por sobrejetividade de `mk`, `dist_mk` e as cotas da 60 em representantes, sem as capstones da 61. As duas constantes estão em ℝ≥0 e suas formas expandidas em ℝ conferem. `LipschitzWith` (ambas), `UniformContinuous` e `Continuous` reobtidos. As duas recuperações coincidem com os teoremas da 60 por `rfl`: isso confere compatibilidade dos tipos por irrelevância de provas, não independência das demonstrações — a 60 é insumo.

**5. Casos que discriminam.**
- R = ∅: toda componente tem uma única classe; membros constantes 1/2 e 1 construídos, perfis distintos, mesmo valor.
- Classes distintas: |c − c′|·e^{−n₀/2} ≤ dist diretamente sobre a `dist` das classes; para 1/4 e 3/4, (1/2)·e^{−n₀/2} ≤ dist e classes diferentes. Os perfis são construídos a partir de η₀, mas **η₀ e as incidências "η₀ toca R" e "η₀ toca r 0" são hipóteses**; nenhuma rede é construída.
- Uso indevido: contraexemplo positivo de que classes iguais não dão perfis crus iguais. A falha controlada R5x sai com código 1 e um único erro de tipo (tem igualdade de `touchFactor`, pede igualdade de `prof`). Essa falha de elaboração, sozinha, não refuta nada; a refutação é o contraexemplo.

Escopo do que o módulo afirma: uma métrica no quociente de **uma** componente, com família e escalas fixas, e a continuidade Lipschitz do funcional descido, com as constantes da 59/60 sem melhoria. Não afirma métrica sobre perfis crus, completude, compacidade, injetividade do funcional nas classes, volume infinito nem gap de massa. Não ampliei o enunciado do candidato nos testes.

Tentativas: na primeira execução, R2 e R4 falharam por deslize meu (três `example` com valor em dados precisavam de `noncomputable`). Fontes e logs dessas tentativas estão em `tests/attempts/`. Corrigi também, antes de executar, um nome de lema da 59 que eu havia suposto em R5.

## 5. Documentação — contagens

O módulo tem **23 declarações**: 19 `theorem`, 1 `abbrev`, 1 `def`, 1 `noncomputable def`, 1 `noncomputable instance`. As três contagens são diferentes entre si, como a fita adverte:

| Contagem | Valor | Quem fica de fora |
|---|---|---|
| Declarações da cadeia | 23 | — |
| Linhas casadas pela regex do README | 22 | a `noncomputable instance` (`instMetricSpace`) |
| Comandos `#print axioms` no módulo | 22 | o `abbrev` (`ProfileClass`) |

Verifiquei o `abbrev` à parte — **verificação minha, não do módulo**: `ProfileClass` depende de `[propext, Classical.choice, Quot.sound]`.

## 6. Segunda passagem — comparação com o construtor

- **Log integral do construtor** (`17d32cef…`): 122 Built únicos / 0 Replayed; 433 certidões com o mesmo conjunto de nomes e as mesmas listas que as minhas; 114 blocos de aviso do projeto iguais à baseline.
- **Diferença de ambiente**: o construtor tem as dependências compiladas do fonte e registra 1.332 Replayed e 4.599 blocos de aviso de dependências; eu uso o cache e registro 0 e 0. Como a fita antecipa, não afeta os módulos do projeto.
- **Teste do construtor reexecutado** (`T61L_api_tests.lean`, `46ba2370…428a`): saída 0, 0 erros, 0 avisos, saída idêntica ao log dele. **As quatro certidões são do construtor**, mesmo reexecutadas por mim.
- **Matriz de declarações do construtor**: 23 linhas, nome e tipo conferem na linha indicada; as 22 linhas de certidão apontam para o comando certo. Os 23 blocos (enunciado e prova) são idênticos aos da cadeia Q1–Q5 do arquivo de viabilidade; o ZIP de viabilidade tem manifesto 8/8.
- **Alcance dos testes do construtor**: não exercitam a invariância por troca de representantes, a reconstrução das cotas sem as capstones nem o uso indevido; isso está nos meus R2, R4 e R5. É limite dos testes dele, não defeito do candidato.

**Imprecisão documental no §1 do 61-L.** A frase "Nenhuma ref `stone61` (local ou remota) antes nem depois" não se sustenta para a branch local:

| | Antes | Depois | Fonte |
|---|---|---|---|
| Branch local `refs/heads/stone61` | não verificável por mim | **existe**, em `bbff8508…` | `git/refs_after.txt`, linha 5; o próprio §5 e o cabeçalho do 61-L |
| Ref remota `stone61` | ausente | ausente | `evidence/remote_before.txt` = `remote_after.txt` (0 ocorrências); minha leitura do remoto hoje |

O correto é: nenhuma ref **remota** `stone61` antes nem depois; a branch **local** foi criada na construção e existe depois. Recomendo errata no relatório 61-L. Não alterei os originais. O candidato não é afetado.

## 7. Limitações

- Assinatura do commit presente, não autenticada.
- Dependências de cache pré-compilado (copiadas da bancada da 60-QA1), não recompiladas do fonte.
- Auditoria não cega, mesma família de modelos, com exposição prévia aos números de referência (§1).
- Uma bancada, uma versão de Lean.
- Os exemplos com distância positiva dependem de incidências fornecidas por hipótese; não construí rede concreta.
- Não auditei a relevância física do resultado, apenas o que o módulo enuncia e prova.

## 8. Preservação

Reconferido ao final: candidato `bbff8508…`, pai `3c91be1c…`, árvore raiz `732c5d47…`; worktree limpo; manifesto `c376bbe9…`; `origin/main` = `Zenodo-v60` = base; nenhuma ref remota `stone61`; push desabilitado; ZIP de transporte intacto (`53cdca76…`). Nenhuma escrita remota. Não iniciei a Pedra 62.

**HARD STOP no SHA auditado `bbff85082a694d9ca136b488e6d1a6973002c1bf`.**
