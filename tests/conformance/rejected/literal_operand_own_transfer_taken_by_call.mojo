@fieldwise_init
struct T(ImplicitlyCopyable, Movable):
    var n: Int


def take(var t: T) -> Int:
    return t.n


def f(ts: List[T], n: Int):
    print(len(ts), n)


def main():
    var t = T(1)
    f([t, t^], take(t^))
