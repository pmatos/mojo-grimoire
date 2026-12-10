@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    def __del__(deinit self):
        pass
    def __deinit__(deinit self):
        pass

def main():
    print(1)
