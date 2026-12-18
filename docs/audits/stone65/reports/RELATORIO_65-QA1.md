# RELATÓRIO 65-QA1 — Auditoria independente do candidato local da Pedra 65

**Data e hora (UTC):** 2026-12-17. Custódia 22:54Z; rebuild limpo 22:55:12–23:09:01Z; congelamento da primeira passagem 23:15:44Z; segunda passagem 23:16–23:25Z.
**Auditor:** QA1 com bancada Lean executável — modelo configurado `claude-fable-5-2`, sessão `session_01KpRqfAYRvBbhSFLQNwVLmV`. Construtor: Claude Fable 5.1 (outra instância).
**Acesso anterior e limites:** auditei as Pedras 60–64 nesta bancada e sou o autor do `QA1_64_evidence.zip` usado como baseline de avisos. A fita, a mensagem do commit e os cabeçalhos já trazem números e objetivos. **Esta auditoria não é cega.** Nenhum outro revisor foi consultado.
**Fita:** `00_FITA_65-QA1.md` da raiz de `PEDRA65_PARA_QA1.zip` (8.931.892 B, SHA-256 `0acf107f63fddd29482b4e92b8ce720f05207bb3d7f0a5dc6d42c30995ed00e6`). Fitas aninhadas não foram executadas.
**Alvo:** C = `7beefe015f4cec81b0cb653385d5e12acacb77be`, pai único X = `465911cca8bee600cb3a301a08a70068d2f22e0a` (Versão 64).
**Ambiente:** Linux x86_64, 2 CPUs; Lean 4.15.0 (11651562caae), Lake 5.0.0; manifesto `c376bbe9…1227`; Git 2.43.0; Python 3.13 (`environment.txt`).

## Veredito

| Eixo | Veredito |
|---|---|
| Custódia e identidade | **PASS NO ESCOPO** |
| Execução (rebuild, avisos, certidões, censo) | **PASS NO ESCOPO** |
| 1. Janelas e lei conjunta | **PASS NO ESCOPO** |
| 2. Medida exterior e normalização | **PASS NO ESCOPO** |
| 3. Cobertura | **PASS NO ESCOPO** |
| 4. Existência e unicidade | **PASS NO ESCOPO** |
| 5. Eventos com janelas variáveis | **PASS NO ESCOPO** |
| 6. Translação | **PASS NO ESCOPO** |
| 7. Integração e ligação à v64 | **PASS NO ESCOPO** |
| Segunda passagem (65-L, 65-A-C1, controles externos) | **PASS NO ESCOPO** |
| **Global** | **PASS NO ESCOPO** — nenhum defeito encontrado |

O escopo é o dos enunciados: existência e unicidade de **uma probabilidade na σ-álgebra produto de `Ω G` com os valores locais da Pedra 64**, sob o regime `0 ≤ β ≤ 1/40000`, `χ` mensurável, `|χ| ≤ 1`, com código mensurável ou grupo boreliano padrão para a existência. **Não concluo DLR, unicidade de Gibbs, gap nem contínuo**, e os cinco módulos também não os afirmam.
Motivação: reconstrução e rebuild próprios, leitura integral dos cinco módulos (1.600 linhas) e testes próprios que podiam falhar — quatro execuções minhas reprovaram por erro meu de elaboração e estão preservadas. O veredito não se apoia em contagens nem na aprovação do construtor.

## 1. Custódia (executado por mim, antes de qualquer leitura de solução)

- Transporte: 18 arquivos, CRC limpo, manifesto 17/17, cobertura exata, sem autoinclusão. Em `SEGUNDA_PASSAGEM`, antes do congelamento, só bytes, SHA-256, CRC e cobertura dos manifestos (`custody_package.txt`).
- Reconstrução **isolada e sem remoto**: `git init`, `index-pack` de `BASE/base64.pack`, limite raso em X, `bundle verify`/`unbundle`. Li `reconstruir.py` e não o executei; usei a rota manual do `RECONSTRUIR.md`.
- X: raiz `f2ff6e0d…`, `Phase3` `84e0553c…`, `LatticeGauge` `760b926a…`. Bundle traz só `refs/heads/stone65` = C e exige X. **C tem pai único X.** C: raiz `10d83078…`, `Phase3` `816b73db…`, `LatticeGauge` `9fe44887…`. `.github` `657f1fd0…` nos dois.
- Seis caminhos, +1.601/−1 (393/303/247/290/367 + `lakefile.toml` 1/1), modos 100644, `diff --check` limpo. **Diff reconstruído byte a byte idêntico** ao entregue (94.260 B). Os 135 módulos anteriores têm blobs idênticos em X e C; nenhum outro caminho mudou. `lakefile.toml`: a lista anterior de 135 globs é prefixo exato, seguida dos cinco novos; 140 globs = 140 arquivos, sem duplicata. `fsck` limpo. `FONTES/` = blobs do checkout (`git_reconstruction.txt`, `diff_reconstruido_65.patch`).
- Assinatura: cabeçalho `gpgsig` presente, **não autenticado** (sem signatários confiáveis). Integridade de objeto não é autenticação.

## 2. Execução (executado por mim)

- Dependências: cópia por hard link dos pacotes da minha bancada da 64 (cache comunitário da Mathlib; origem declarada); **9/9 revisões reais iguais ao manifesto**; sem `lake update`; **nenhum artefato do projeto reaproveitado**. Manifesto idêntico antes das dependências, antes e depois do build.
- `lake build` integral, cópia limpa: exit 0, 829 s; **140 Built distintos, 0 Replayed, 0 linhas de erro, 0 `sorryAx`**. stdout/stderr integrais em `build_full_clean.log`.
- **Avisos:** 114 blocos completos; multiconjunto com multiplicidade **igual** ao do baseline `docs/audits/stone64/packages/QA1_64_evidence.zip` lido de dentro de X (`c7f9f994…e2c6`, manifesto interno 73/73, byte-idêntico ao que entreguei); **0 nos cinco módulos novos**; 0 blocos de dependências nos dois logs.
- **Leitor próprio das certidões:** 1.017 saídas, 1.017 nomes distintos (177 multilinha, 19 sem axiomas, 7 com apóstrofo, 41 com Unicode). **853 herdadas:** mesmo nome, módulo, arquivo:linha:coluna, multiplicidade, ordem dentro de cada um dos 54 módulos e mesmos axiomas. **164 novas:** 50/36/20/27/31, uma por declaração explícita, emitidas pelo módulo que declara, na ordem do fonte, na linha do seu comando; conjuntos: trio completo 142, `{propext, Quot.sound}` 20, vazio 2. Nada fora de {propext, Classical.choice, Quot.sound}; nenhuma omissão ou duplicação.
- **Censo pelo método do README:** 47.296 linhas LF, 2.534 linhas de declaração, 1.017 comandos em arquivo (base 45.696 / 2.370 / 853). Nos cinco módulos, 164 linhas de regex = 164 declarações explícitas = 164 comandos (as três linhas `instance` casam com a regex e têm comando). Não somei testes, os 11 gerados da sonda nem os três comandos do CI.
- **Higiene (leitor próprio, comentários removidos):** nenhum `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`, `attribute`, `notation` nem supressão de lint em código; três instâncias (`ν_isProbabilityMeasure`, `ρ_isFiniteMeasure`, `muInf_isProbabilityMeasure`); nenhuma dependência opaca.

## 3. Primeira passagem — os sete eixos

Testes próprios em `tests/u0`–`u9`, compilados contra a API do candidato com os **meus** `.olean`: 136 teoremas nomeados, 27 definições, 20 exemplos anônimos; 159 certidões individuais no congelamento e 4 depois (§5); todas em subconjuntos do trio, sem `sorryAx`. Por declaração do candidato: **50 rederivadas, 60 aplicadas, 54 apenas lidas** (`65_QA1_DECLARATION_MATRIX.tsv`). "Rederivada" foi verificado mecanicamente — a prova própria não menciona a declaração —, mas pode aplicar outras do candidato; a matriz de testes diz quais.

**Eixo 1 — Janelas e lei conjunta.** Seção própria por preenchimento com constante **arbitrária** (sem `One G`); as duas direções local ⇄ cilindro mensurável por rotas próprias; a base não depende do preenchimento. Janela vazia: só `∅` e `univ` são locais, e a marginal é a massa unitária. Leitura redundante por janela maior dá o mesmo evento; janelas **não comparáveis** `{p}`, `{q}`: o evento que lê os dois elos é local em `{p,q}` e em nenhum dos singletons. Compatibilidade das marginais rederivada sem `isProjectiveMeasureFamily_ν`. **Teste de detecção (sinais, β = 0):** a lei "um sinal uniforme copiado em todos os elos" tem a lei certa de um elo e é **rejeitada** pelo evento da plaqueta (0 contra 1/2); logo a lei local não é determinada pelas marginais de um elo. Limite deste teste: em β = 0 a lei verdadeira **é** o produto; ver A-2.

**Eixo 2 — Medida exterior e normalização.** `P` real; `w = ofReal P`; `q = w` em `Loc` e `⊤` fora; `mstar ≤ q`; `lam = mstar` nos mensuráveis. Num conjunto **não local** (lê infinitos elos): `q = ⊤`, `w ≠ ⊤`, `mstar < q`. Cortar esse conjunto por um evento local: a desigualdade de `q` é o trivial `… ≤ ⊤`, e a igualdade de Carathéodory de `mstar` vale assim mesmo. Passagem `Cover` → massa um → `lam = w` refeita **sem `lam_loc`**, por subtração em ℝ≥0∞ (`w A = 1 − w Aᶜ ≤ 1 − lam Aᶜ = lam A`). Recíproca do critério por rota própria. Sentido da inclusão: σ-álgebra produto ⊆ Carathéodory (a outra não é afirmada). Sem `Cover` só se tem `lam univ ≤ 1`.

**Eixo 3 — Cobertura.** Rastreador próprio sobre os termos do núcleo (fecho transitivo das constantes): **`cover_of_code` não alcança `StandardBorelSpace`, `IsProjectiveLimit`, `lam`, `mstar`, `q`, `muInf`, `HasLocalLaw` nem `exists_code`** — nem por instância; a asserção falharia se alcançasse, e o rastreador foi controlado num caso positivo. Alcança `hasSum_P_iUnion` e `tendsto_A_ind_antitone_empty` da 64 (σ-aditividade de `ν` em **uma** janela) e `Measure.pi` (lei produto de volume finito): insumos de volume finito, nenhuma solução global. Leitura da prova: a ampliação é feita em `Win Bits (s n)`; o custo é `ρ = ν.map encW`; os erros `δₙ` são somáveis com soma `< 1 − W`; a subcobertura finita é das ampliações abertas; a volta à rede usa `encAll` e, no custo, só a inversa à esquerda; a totalidade do decodificador é usada para cobrir o produto compacto. **Onde entram as hipóteses:** `StandardBorelSpace` só em `exists_code` (injeção mensurável em `ℕ → Bool` promovida a mergulho); o elemento escolhido de `G` é o valor do decodificador **fora da imagem** (`cover_of_standardBorel` usa `1`). Código não sobrejetivo dos sinais com decodificador total e uma sequência de bits fora da imagem: `Cover` vale por ele, e `b ∘ r ≠ id`. Isolamento próprio: `Cover` já vale para qualquer `G` com mergulho mensurável em `ℕ → Bool`.

**Eixo 4 — Existência e unicidade.** Com **Regime** apenas: família projetiva, `lam ≤ w`, **unicidade**, critério. Com **Cover**: `lam` tem a lei local. Com **Code**: `Cover`. Com **StandardBorelSpace**: um código. As duas implicações lei local ⇄ limite projetivo refeitas à mão. **Unicidade própria** pelo π-sistema dos cilindros mensuráveis: duas soluções são iguais **como medidas**, sem pressupor uma terceira, sem cobertura, código ou hipótese boreliana; coincidem em todo conjunto, local ou não. Existência ⇔ `Cover` (próprio). **`muInf` é definição** (`muInf = lam` por `rfl`), não escolha; seu tipo **não** carrega `StandardBorelSpace`: é `lam` para todo `G`, e só é probabilidade com a lei local onde há `Cover`.

**Eixo 5 — Janelas variáveis.** Família "primeiro elo da sequência com valor em `B`": local em janelas crescentes, dois a dois disjunta, união **não local contra uma janela finita arbitrária** (dado `s`, escolho um elo fora de `s` e duas configurações que coincidem em `s`). Igualdade com a **medida global à esquerda**, `μ(⋃) = ∑' ofReal(P(Eₙ))`, por derivação própria e pelo teorema do candidato. Separadamente: a hipótese do `HasSum` real (união local) é **falsa** para toda janela aqui; ainda assim a série real converge a `(μ(⋃)).toReal` (consequência nova). Continuidade em ∅: família decrescente com interseção vazia e **inexistência efetiva** de suporte comum (não só janelas declaradas crescentes; o contraste com suporte comum também está provado); o teorema da 64 não se aplica e o da 65 dá `P → 0`. Hipóteses satisfazíveis em `ℝ`. Nenhuma independência usada.

**Eixo 6 — Translação.** Com `v = (1, −2, 0, 3)`: a pré-imagem por `T v` do evento no elo `l` lê `l + v`; é local em `{l+v}` e **não** em `{l−v}` nem em `{l}`; a janela do candidato é exatamente `{l+v}`. Distinção: `HasLocalLaw.map_T` preserva os **valores** locais do push-forward; a **igualdade de medidas** exige a unicidade. Prova própria de que **toda** solução é invariante, só com o regime: sem hipótese boreliana, sem código, sem invariância adicional de `μm`. É simetria da rede; nada sobre transformações de gauge.

**Eixo 7 — Integração e v64.** Integrabilidade antes da integral (própria). `ε > 0` é necessário: em `ε = 0` a "aproximação" é 0. Níveis negativos: `−ε/2` cai no nível `−1` (piso). Truncamento: `idx ε 0 = {0}`; `C = 0` não é caso especial. **Erro refeito nos dois lados por monotonicidade** (`step ≤ f ≤ step + ε`), passo do meio por indução própria, e `∫ f dμ = ω f` próprio por argumento direto em ε. De `Aseq` à integral; erro de volume finito `K64 C |s| · E R`; limiar uniforme com a **ordem dos quantificadores da 64** (`d, n, C₀, ε` → `M₀` → todo observável da classe). Constantes, indicadores (`= P A = (μ A).toReal`), quadrados na mesma configuração. Sinais em β = 0: média 0, quadrado 1, **variância 1 em distância zero**; a covariância da 63 só para `k ≥ 1` (`cinf` não é estendido).

**Desafio opcional (feito, fora do candidato).** Sinais, β = 0; sequência injetiva de elos começando pelos quatro da plaqueta da origem. O evento "algum sinal da sequência é negativo" **não é local** (janela finita arbitrária) e tem **probabilidade ≥ 1/2** sob toda medida com a lei local: contém o evento "produto da plaqueta = −1", de valor exatamente 1/2. Só monotonicidade; nenhuma independência. Não calculei o valor exato.

## 4. Segunda passagem

- **Cadeia de custódia:** ZIP da fita de construção 10/10; materiais da 65-A 94/94; ZIP 65-L 118/118; cobertura exata nos três. Originais com os bytes e hashes citados. Cópias internas (adendo, bundle, diff, cinco fontes, `lakefile`, fita, quatro controles, fontes e 51 tentativas/logs de A) byte-idênticas. Registros Git do construtor coincidem com a minha reconstrução.
- **A → L:** corpos dos cinco módulos idênticos aos fontes finais de A (0 linhas divergentes, comparação minha); imports: o primeiro mantém os dois da v64, cada um dos demais importa o predecessor.
- **Quatro controles externos reexecutados contra C** (diretório privado novo, ordem documentada, meus `.olean`; **não são testes meus**): `T65L_Tests`, `T65L_TestsSign`, `T65L_Sonda`, `T65L_Pontes` — rc 0, 0 erros, 0 avisos; os quatro logs brutos são **byte-idênticos** aos do construtor.
- **Integrador:** 248 `#check` e 248 `#print axioms` = **164 + 73 + 11**; os 11 gerados são 2 construtores e 9 projeções de `Regime` e `Code`. Lista do núcleo = meu inventário; mapa = meu build; tipos = meu `u0`; tipos e mapas iguais aos do integrador da 65-A. 19 nomes com `StandardBorelSpace` no tipo impresso, `muInf` fora deles.
- **Seis pontes P1–P6:** seis certidões, trio completo, log idêntico.
- **Leituras brutas × derivadas.** `state/own_reader.txt` registra "same order as baseline: **False** | same (module, axioms) map: **False**"; `state/own_reader_map.txt` registra **True/True**. Reexecutei o script do construtor (saída idêntica à registrada, também sobre o meu log) e o meu leitor: os dois `False` vêm de comparar **por índice global** — o Lake imprime os módulos na ordem em que terminam; a primeira divergência está no índice 21. **Por nome e posição no fonte** os 853 herdados coincidem em (módulo, linha, axiomas) e na ordem dentro dos 54 módulos; os 1.017 do log do construtor coincidem com os do meu. `mapa_clean.tsv` = minha tabela. O `False` do segundo campo não indica divergência; é um teste mal alinhado (D-2).
- **Dois logs limpos e três execuções distintas:** `build_directed.log` é build **dirigido** (5 Built, 75 Replayed do projeto) — não vale como rebuild integral; a execução integral iniciada por engano e interrompida **não tem log preservado** e só existe como declaração (A-6); o rebuild integral **válido** é `build_full_clean.raw.log` (140/0, 114 blocos; 1.332 linhas de dependências em replay, separadas).
- **ADENDO_65-A-C1:** os cinco itens se confirmam nos registros — 1.906 LF (o relatório A diz 1.905); 164 de núcleo e 73 de teste com as espécies citadas; 19 nomes com a hipótese boreliana; 24 tentativas, 8 com `rc=1`, a quinta de Windows por erro de comando; três hashes realocados.
- **Cabeçalhos × tipos:** não encontrei afirmação de cabeçalho contrariada por tipo impresso. A segunda passagem não alterou nenhuma conclusão preliminar.

## 5. Erros meus e congelamento

| Teste | Execuções | Causa (minha, alvo inalterado) |
|---|---:|---|
| u2 | 2 | `measurable_pi_apply` sem ascrição de tipo |
| u3 | 2 | faltou `show` antes de `Function.extend_apply'` |
| u5 | 2 | instância de ordem não resolvida num lema sobre `ℝ` |
| u7 | 2 | resto de `field_simp`; lema de inclusão errado |
| u0, u1, u4, u6, u8, u9 | 1 | — |

Falha de elaboração não é refutação; nenhuma apontou defeito de C. Congelamento **antes** da segunda passagem: `PRELIMINARY_CONCLUSIONS_first_pass.md`, SHA-256 `fc3505172bb10c591829738015bbeb4baee0fe9f83a7b88c763c43fc7c6b1d69`, 23:15:44Z, com inventário e hashes de 45 arquivos (fontes, tentativas, logs, resultados). **Depois** do congelamento, em cópias com prefixo intacto (`tests/post_freeze/`), imprimi as 4 certidões individuais que faltavam (`collectLG`, `allUsed`, `fillc`, `measurable_fillc`); a primeira versão está preservada.

## 6. Achados

**Defeitos:** nenhum.

**Imprecisões documentais (nenhuma altera enunciado ou prova):**
- **D-1** `README.md` em C ainda traz as contagens da Versão 64 (135 módulos, 45.696, 2.370, 853). Fora dos seis caminhos e esperado num candidato de construção; pendência para a publicação.
- **D-2** `state/own_reader.txt` imprime dois `False` que são artefato de comparação por índice global; a leitura correta está em `own_reader_map.txt`, **cujo script gerador não está no pacote**. Reproduzi as duas.
- **D-3** O cabeçalho de `build_directed.log` rotula como `tree=` o SHA do commit X.

**Limites do modelo (escopo declarado):**
- **L-1** Unicidade é da extensão de **todas** as leis de janela finita; não é unicidade entre estados de Gibbs, e as leis de um elo não a determinam.
- **L-2** Existência provada com código mensurável ou grupo boreliano padrão; fora disso resta o critério `Cover`, sem prova de impossibilidade. `muInf` está definido para todo `G` e só tem significado onde `Cover` vale.
- **L-3** Invariância por translações da rede; nada sobre gauge. Representação integral para observáveis locais limitados; covariância só para `k ≥ 1`.

**Limitações da auditoria:**
- **A-1** 54 das 164 declarações foram apenas lidas (com tipo impresso), em geral lemas auxiliares usados pelas que testei.
- **A-2** O teste de detecção rejeita uma lei correlacionada com marginais certas; em β = 0 a lei verdadeira é o produto, e um teste que separasse a lei verdadeira do produto em β > 0 exigiria `ω(fZ) ≠ 0`, que a biblioteca não fornece.
- **A-3** Instanciei `StandardBorelSpace` só para o grupo de dois sinais; os grupos unitários do projeto não foram instanciados.
- **A-4** Assinatura não autenticada. **A-5** Bancada de 2 CPUs com cache de dependências reaproveitado. **A-6** A execução interrompida do construtor não é verificável por mim. **A-7** Quatro certidões próprias só depois do congelamento.

Não corrigi nada; o candidato permanece intacto.

## 7. Estado final

Worktree limpo em C; manifesto inalterado; repositório isolado sem remoto. Nenhum commit, push, PR, CI remoto, tag, Release, Zenodo ou envio a terceiros; originais do construtor intactos; Pedra 66 não iniciada. **HARD STOP em C.** Retorno só para Ju.

## 8. Entregáveis

`RELATORIO_65-QA1.md` (este), `65_QA1_DECLARATION_MATRIX.tsv` (164 linhas de dados), `65_QA1_TEST_MATRIX.tsv`, `QA1_65_evidence.zip` (manifesto `SHA256SUMS_65-QA1.txt`, cobertura exata, excluído só ele; cópias idênticas dos três). Bytes e SHA-256 dos quatro: na mensagem de entrega.
