def g(a: Int, c: Bool):
    var b = 1
    (a if c else b) = 3


def main():
    g(1, True)
