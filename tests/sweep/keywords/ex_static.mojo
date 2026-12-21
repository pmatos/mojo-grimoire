struct S:
    var n: Int

    @staticmethod
    def mk(a: Int, b: Int):
        print(a, b)


def main():
    S.mk(b=1, a=2)
