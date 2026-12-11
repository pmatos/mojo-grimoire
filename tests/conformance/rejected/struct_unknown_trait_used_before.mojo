def main():
    var s = S(1)
    print(s.x)


@fieldwise_init
struct S(Nope):
    var x: Int
