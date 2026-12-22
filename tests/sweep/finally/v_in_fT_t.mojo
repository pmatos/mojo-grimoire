

@fieldwise_init
struct H(Movable):
    var t: Int


def take(var a: Int):
    print("take", a)


def f() -> Int:
    var h = H(1)
    try:
        print("try")
        return h.t^
    finally:
        print("fin")
        take(h.t^)


def main():
    var g = f()
    print("got", g)
    print("end")
