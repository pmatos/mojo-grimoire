struct S(Nope):
    var x: Int

    def __del__(self, y: Int):
        pass


def main():
    print(1)
