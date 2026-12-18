# A copied literal does not bind a mut String parameter (#238).
def m(mut s: String):
    s += "x"


def main():
    var c = "ab".copy()
    m(c)
