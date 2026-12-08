# A `mut` parameter has a memory origin, and the binding may change it.
def bump(mut a: Int):
    ref c = a
    c = 5
    print(a)


def main():
    var x = 1
    bump(x)
    print(x)
