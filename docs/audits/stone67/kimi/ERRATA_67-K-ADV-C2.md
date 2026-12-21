# ERRATA 67-K-ADV-C2 — procedência da errata (documental)

**Fita:** 67-K-ADV-C2, exclusivamente documental, autorizada em 2026-12-21. **Alvo imutável:** C = `b30f4bce1e16bf94736ee27aa0087c5a0901e72a`, pai S66 = `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`. **Originais preservados:** `RELATORIO_67-K-ADV.md` e `ERRATA_67-K-ADV-C1.md` permanecem intactos; esta peça é separada. **Posição sobre C: inalterada — PASS NO ESCOPO.**

## 0. Custódia desta passagem

CRC limpo; 11 entradas, sem duplicatas nem caminhos inseguros; manifesto raiz 10/10 com cobertura exata (excluído só o próprio). Os dois textos em `ORIGINAIS/` conferem **byte a byte com as minhas próprias cópias entregues** (não apenas com a cópia recebida): relatório `c03dcdb7…4a`, errata C1 `760dd048…0689`. `HISTORICO/` traz fitas e índices anteriores (fita ADV `9381d8ee…` e fita C1 `46f5113a…` conferem com os envios que recebi); os índices não incluem os arquivos enumerados. As três leituras (`base66/LocalWindowMarginals.txt`, `base66/WilsonSingleLinkLaw.txt`, `candidato/WilsonCommonShare.txt`) são cópias históricas fornecidas para leitura — usadas apenas para conferência pontual. Não há material novo da QA1, objeto Git ou programa para rodar, e nada disso foi executado.

## 1. O que estava disponível e quando

**Antes do parecer original:** nenhum texto, resumo ou arquivo da QA1. Documentado: o pacote base da 67 (manifesto aninhado 44/44) continha fita, custódia, pack, bundle e roteiro de reconstrução — e a própria fita declarava não levar resultados da equipe, ensaios nem logs. O que foi efetivamente consultado na revisão inicial: o candidato C e as minhas recomputações. O parecer original é independente da QA1.

**Entre o parecer e a C1:** o adendo `ADENDO_67-QA1-A1.md` chegou como **arquivo avulso** na mesma mensagem do pacote C1 — e de fato **não consta** do manifesto do ZIP C1 (5 entradas), coerente com envio à parte. Identificação: o próprio cabeçalho do adendo («a mesma instância da 67-QA1, modelo configurado `claude-fable-5-2`»). Ordem relativa documentada nesta conversa: parecer original entregue primeiro; depois chegaram juntos adendo, fita C1 e pacote C1; a errata C1 foi escrita depois da leitura de ambos. **Incertezas declaradas:** não consigo estabelecer se o texto do adendo confere com algum original da QA1 (não tenho o original); não fixo horários além dos metadados de upload; não concluo ausência de acesso pela ausência no ZIP — o avulso existia.

**O que foi lido, o que foi conferido, o que veio de terceiros:** as alusões a `W2_c_not_exact`, `A1_overlap`, ordem dos sorteios, W9 e `P6_null` vieram da leitura do adendo (terceiro). `A1_overlap` e a ordem dos sorteios foram **recomputados por mim depois da leitura**, com a minha própria máquina (geometria e lei do bloco construídas na revisão inicial, antes de qualquer material da QA1) — verificação independente após leitura, **não** descoberta cega. W9 e `P6_null` foram conferidos por álgebra/lógica, sem Lean. `W2_c_not_exact` foi apenas lido, sem recomputação. **O que se sustenta sem esses itens:** tudo o que a errata C1 registra sobre os cinco grupos da fita — a fita C1 (canal da Ju) já continha as alegações de cotas impressas; fatoração, intervalos, cadeia de refutação, contraexemplo do eixo 5, sobreposição do orçamento e rastreabilidade foram refeitos por mim. Os itens do adendo são confirmações secundárias, rotuladas como tal no §6 da C1; o veredito não repousa sobre eles. Não solicitei nem procurei o outro parecer.

**Correção de atribuição (aceita):** os 12.040.470 B, `68a5019d…`, são do **transporte enviado à QA1** (consta do §0 do próprio adendo), não das evidências devolvidas por ela. Minha C1, §0, chamou-o de «pacote de evidências da coordenação» — retifico para «transporte enviado à QA1». Não tive acesso a esse transporte nem ao `QA1_67_A1_evidence.zip`; o número e o hash foram citados do texto do adendo. A retificação cabível é só o rótulo.

## 2. O que foi executado

**Revisão inicial (67-K-ADV):** a reconstrução Git estava prevista e foi executada **localmente** (init, index-pack do pack fornecido, marcador shallow, update-ref, bundle verify, unbundle, checkout destacado, recomputação de árvores, fsck) — sem remoto, sem Lean, sem tocar originais.

**Passagem C1 — declaro um desvio:** a fita C1 dizia «Sem Git, remoto, Lean ou nova investigação geral». O sandbox havia apagado o espaço de trabalho entre turnos, e a própria fita mandava ler passagens pertinentes dos originais; para cumprir as retificações usei **Git local** na mesma receita (reconstrução a partir dos objetos fornecidos) e leituras/greps locais. A frase da minha C1 «reconstrução refeita nesta passagem» é temporalmente correta — o desvio é que a passagem havia dito «Sem Git». Alcance: somente leitura local sobre objetos fornecidos; sem remoto; sem Lean; sem escrita em C ou nos originais. As linhas citadas na C1 (ex.: `KΛ_one_eq` em WilsonBlockLaw:297, `self_mem_star` em WilsonIncidentGeometry:269, `Z_pos` em WilsonSingleLinkLaw:173) vêm dessa leitura — e, onde a C2 fornece cópia histórica sobreposta, conferem (ex.: `Z_pos` inicia em 173 na cópia fornecida; campos de `Regime` em LocalWindowMarginals:190–194). **Limite declarado:** não preservo transcrição integral dos comandos além dos registros de chamada da sessão; não reproduzo comandos agora, conforme a fita.

**Distinção entre passagens:** remoto — nunca usado em nenhuma; Lean — nunca executado em nenhuma; alterações em originais — nenhuma; Git local — usado na inicial e (em desvio declarado) na C1; nesta C2, nenhum Git, inclusive local.

## 3. Redações breves (aceitas)

- **C1, §2.4:** concordo e retifico «o enunciado nem se forma». O correto: na σ-álgebra trivial de um grupo não trivial, a **proposição é bem formada**; o que não se dispõe é da hipótese `hg` de mensurabilidade do singleton (WilsonCommonShare, 521–524), sem a qual a rota da prova não se invoca e a identidade não se afirma.
- **C1, §2.1:** o tipo `Regime` fica descrito com seus quatro campos: `hβ : 0 ≤ β`, `mχ : Measurable χ`, `hχabs : |χ g| ≤ 1`, `hsmall : β ≤ 1/40000` (LocalWindowMarginals, 190–194, cópia fornecida). A referência a `Z_pos` começa em **WilsonSingleLinkLaw:173**. Não alego necessidade de todas as hipóteses.
- **C1, §1:** retiro a estimativa genérica de erro de truncamento «~10⁻⁵²», sem objeto e parâmetro especificados. As cotas racionais corrigidas bastam; o desafio não foi refeito.

## 4. Efeito sobre a independência de cada etapa e veredito

- **Parecer original:** independente da QA1 (nenhum material da QA1 no meu canal antes da entrega).
- **Errata C1:** verificação independente dos cinco grupos da fita (que já trazia as alegações); itens do adendo são confirmações secundárias pós-leitura, rotuladas; o desvio de Git local na reconstrução está declarado acima e não afeta os originais nem C.
- **Errata C2:** estritamente documental; nada executado além de leitura das cópias fornecidas e dos meus originais.
- **Veredito sobre o mesmo C: MANTIDO — PASS NO ESCOPO.**

**HARD STOP documental.** Sem Git inclusive local, remoto, Lean, scripts históricos, nova reconstrução, alteração de C, consulta a outras bancadas, publicação, integração ou Pedra 68.
