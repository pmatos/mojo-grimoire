struct A(Movable):
    var x: Int

    def __del__(deinit self: Int):
        pass

def main():
    print(1)
