def main():
    for i in range(3):
        try:
            if i == 0:
                continue
            if i == 1:
                raise Error("item")
            break
        except e:
            print(e)
        finally:
            print(i)
