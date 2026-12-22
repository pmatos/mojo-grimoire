# An integer literal is an `Int` before it converts, and a typed number
# takes the overload of its own type.
def f(x: Int8):
    print("Int8", x)


def f(x: Int):
    print("Int", x)


def main():
    f(5)
    f(Int8(5))
