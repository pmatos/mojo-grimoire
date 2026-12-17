@fieldwise_init
struct W(Movable):
    var b: Bool

    def __getitem__(self, i: Int) -> Bool:
        print("get", i)
        return self.b

    def __setitem__(mut self, i: Int, v: Bool):
        self.b = v


def main():
    var w = W(True)     # W declares __getitem__, which prints, and __setitem__
    var r = w[0] or False
    print(r)
