struct S(TrivialRegisterPassable, Nope):
    var x: Int

    def __del__(deinit self):
        pass


def main():
    print(1)
