

@fieldwise_init
struct H(Movable):
    var t: String


def take(var a: String):
    print("take", a)


def f() -> String:
    var h = H(String("s1"))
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
