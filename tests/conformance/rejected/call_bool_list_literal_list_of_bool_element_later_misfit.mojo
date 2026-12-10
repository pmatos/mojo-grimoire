def f(a: List[Bool], c: Int) -> Int:
    return c

@fieldwise_init
struct S(Copyable):
    var n: Bool

def main():
    print(f([[1]], S(True)))
