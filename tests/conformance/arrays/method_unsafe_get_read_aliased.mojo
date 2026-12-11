def f(a: Array[Int, 3]):
    print(a.unsafe_get(a.unsafe_get(0)))
def main():
    f([0, 0, 0])
