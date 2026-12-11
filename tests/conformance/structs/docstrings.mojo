@fieldwise_init
struct S(Copyable):
    """A struct.

    # not a comment
    """
    var x: Int
    """The field x."""
    var y: Int; var z: Int
    """The field z."""

    # a comment
    var w: Int

    """The field w."""  # a comment
    ;
    var v: Int
    """The field v."""
    ; var u: Int
    """The field u."""

    def sum(self) -> Int:
        """A method.
        more."""
        return self.x + self.y + self.z + self.w + self.v + self.u


struct T:
    """Doc."""
    pass


def main():
    var s = S(1, 2, 3, 4, 5, 6)
    print(s.sum())
