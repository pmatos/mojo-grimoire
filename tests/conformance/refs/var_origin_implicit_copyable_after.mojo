@fieldwise_init
struct T(ImplicitlyCopyable, Movable):
    var xs: List[Int]

def f(var a: T) -> ref [a] T:
    return a


def main():
    var t = T([1, 2])
    ref r = f(t)
    t.xs.append(5)
    print(len(r.xs))
