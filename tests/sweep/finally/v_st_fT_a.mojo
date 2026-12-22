

@fieldwise_init
struct H(Movable):
    var t: String


def f() -> String:
    var h = H(String("s1"))
    try:
        print("try")
        return h.t^
    finally:
        print("fin")
        h.t = String("s9")
        print("read", h.t)


def main():
    var g = f()
    print("got", g)
    print("end")
