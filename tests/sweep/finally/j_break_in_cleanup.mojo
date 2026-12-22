def main():
    for i in range(3):
        try:
            print("try", i)
        finally:
            if i == 1:
                break
        print("next")
    print("end")
