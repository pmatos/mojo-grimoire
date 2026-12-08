# `a` is an `Int` passed `read`, which Mojo copies: the binding has no
# memory origin.
def show(a: Int):
    ref c = a
    print(c)


def main():
    show(1)
