@fieldwise_init
struct S:
    var x: Int

    def get(self, out r: Int):
        r = 9
        return 3


def main():
    var s = S(1)
    print(s.get())
