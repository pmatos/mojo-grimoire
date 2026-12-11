def main():
    var a = [0, 0, 0]
    ref i = a[0]
    print(a.unsafe_get(i))
