# The same rule, with the `imm` keyword written out.
def show(imm a: Int):
    ref c = a
    print(c)


def main():
    show(1)
