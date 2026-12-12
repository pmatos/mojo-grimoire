def seven() -> Int:
    return 7

@fieldwise_init
struct Ops(Movable):
    var copy: def() thin -> Int

def main():
    var ops = Ops(seven)
    print(ops.copy())
