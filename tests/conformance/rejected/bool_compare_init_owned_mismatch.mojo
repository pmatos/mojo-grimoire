@fieldwise_init
struct S(Movable):
    var n: Int

    def __eq__(var self, other: Bool) -> Bool:
        return True


def main():
    var x = 1
    var s = S(1)
    print([[x]] == s)
