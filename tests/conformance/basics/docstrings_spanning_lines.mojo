def f():
    """Doc.
    more."""
    print(1)


def main():
    f()
    print("""a

# not a comment
  b""")
    print("""x""", """y
z""", 2)
    """a
    b"""
    ; print(3)
