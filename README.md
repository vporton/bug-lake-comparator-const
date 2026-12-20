# A bug in `lake compare`

`lake compare` produces a meaningless error, when it should run this code successfully:
```
error: Const does not match between challenge and target 'e1'
```

I tried to make the example minimal, but even small changes in code make it pass.