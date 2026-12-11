def f(a: Bool) -> Bool:
    return a

@fieldwise_init
struct S(Copyable):
    var n: Bool

def main():
    var s = S(True)
    print(f([s.n]))
