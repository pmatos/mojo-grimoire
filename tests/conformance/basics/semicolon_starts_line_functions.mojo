def f():
    print(1)
    return
    ; print(2)


def g(): print(3)
    ; print(4)


def h():
    """Doc."""
    "not a docstring"
    ; print(5)
    if True:
        """Nor this."""
        ; print(6)


def main():
    f()
    g()
    h()
    print(7)
    ;
