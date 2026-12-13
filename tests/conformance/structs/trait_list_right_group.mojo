struct S(Movable & (Copyable & ImplicitlyCopyable)):
    var x: Int


def main():
    print(1)
