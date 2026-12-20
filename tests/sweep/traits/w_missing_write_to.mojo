@fieldwise_init
struct S(Writable):
    var n: Int


def main():
    print(S(2))
