@fieldwise_init
struct NoneType(Movable):
    var b: Bool
def f(a: NoneType) -> Bool:
    return a.b
def main():
    print(f(NoneType(True)))
