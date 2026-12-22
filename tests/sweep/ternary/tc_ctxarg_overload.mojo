def g(x: Float64):
    print("F", x)


def g(x: String):
    print("S", x)


def main():
    var c = True
    g(1 if c else 2.5)
