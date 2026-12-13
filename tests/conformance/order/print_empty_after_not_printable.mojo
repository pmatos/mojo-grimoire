@fieldwise_init
struct T(Copyable):
    var n: Int


def main():
    var x = T(1)
    print([x], [])
