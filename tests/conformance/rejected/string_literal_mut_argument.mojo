# A literal is not a place, so it cannot be passed mut (#238).
def m(mut s: String):
    s += "x"


def main():
    m("a")
