@fieldwise_init
struct K(Copyable):
    var v: Int


def main():
    var f: def(K) thin -> Int
    print(1)
